"""Write the pull request comment as a bundle (tribrach.pr-comment.v1).

    python3 bundle.py OUT_DIR COMMENT_MD PR HEAD_SHA KEY STATUS FAIL_ON

OUT_DIR gets pr-comment.json and comment.md. The action uploads the folder
as the artifact `tribrach-pr-comment` (or `tribrach-pr-comment-<key>`), so a
workflow_run job or a GitHub App can post the comment where this job's own
token can't, such as on a pull request from a fork. Whoever posts it must
treat it as untrusted: a fork controls the run that made it.
"""
import json
import os
import re
import sys


def main(a):
    out, comment, pr, head, key, status, fail_on = a[1:8]
    if not re.fullmatch(r"[0-9a-f]{40}", head):
        sys.exit("TR0801 head_sha is not a 40-hex commit")
    if not re.fullmatch(r"[A-Za-z0-9._/-]{0,64}", key):
        sys.exit("TR0802 key may use letters, digits and . _ / - (64 at most)")
    os.makedirs(out, exist_ok=True)
    with open(comment, encoding="utf-8") as f:
        text = f.read()
    with open(os.path.join(out, "comment.md"), "w", encoding="utf-8") as f:
        f.write(text)
    meta = {"format": "tribrach.pr-comment.v1", "pull_request": int(pr),
            "head_sha": head, "key": key, "status": int(status or 0),
            "fail_on": fail_on}
    with open(os.path.join(out, "pr-comment.json"), "w", encoding="utf-8") as f:
        json.dump(meta, f, indent=2)
        f.write("\n")
    # Artifact names can't hold "/".
    print("tribrach-pr-comment" + ("-" + key.replace("/", "-") if key else ""))


if __name__ == "__main__":
    main(sys.argv)
