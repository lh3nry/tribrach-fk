# Spec check

Each requirement in `SPEC.md` with the rules that state it. A rule records the stamp of the
text it was written from, so editing a requirement shows here until its rule is read again.

7 requirements: 6 current, 0 changed since their rule, 0 with no rule, 0 with an open question, 1 declared not a rule.

## US1-AS1

> **Given** one seat is free, **When** a customer books, **Then** one more seat is taken.

Status: a rule states it, written from this text. Stamp `94375348c9b8bd86`.

Rule **Booking**: Booking takes one more seat while one is free. Approved by product-owner.

| Before | Action | After |
| --- | --- | --- |
| 0 of 2 taken | `book` | 1 of 2 taken |
| 1 of 2 taken | `book` | 2 of 2 taken |

## US1-AS2

> **Given** both seats are taken, **When** a customer books, **Then** nothing changes.

Status: a rule states it, written from this text. Stamp `5cc3a96fab05e870`.

Rule **Booking when full**: Booking when both seats are taken changes nothing. product-owner approved an earlier version; needs a new look.

| Before | Action | After |
| --- | --- | --- |
| 2 of 2 taken | `book` | 2 of 2 taken |

## US2-AS1

> **Given** a seat is taken, **When** a customer cancels, **Then** one seat is freed.

Status: a rule states it, written from this text. Stamp `d08e788a8ed8d647`.

Rule **Cancelling**: Cancelling frees one seat, if any is taken. support-lead asked for new wording.

| Before | Action | After |
| --- | --- | --- |
| 0 of 2 taken | `cancel` | 0 of 2 taken |
| 1 of 2 taken | `cancel` | 0 of 2 taken |
| 2 of 2 taken | `cancel` | 1 of 2 taken |

## FR-001

> Booking MUST take exactly one seat while a seat is free.

Status: a rule states it, written from this text. Stamp `60b10264a6bd8d40`.

Rule **Booking**: Booking takes one more seat while one is free. Approved by product-owner.

| Before | Action | After |
| --- | --- | --- |
| 0 of 2 taken | `book` | 1 of 2 taken |
| 1 of 2 taken | `book` | 2 of 2 taken |

## FR-002

> Booking when both seats are taken MUST change nothing.

Status: a rule states it, written from this text. Stamp `06232a50d644f548`.

Rule **Booking when full**: Booking when both seats are taken changes nothing. product-owner approved an earlier version; needs a new look.

| Before | Action | After |
| --- | --- | --- |
| 2 of 2 taken | `book` | 2 of 2 taken |

## FR-003

> Cancelling MUST free one seat, if any is taken.

Status: a rule states it, written from this text. Stamp `2f60d84b63623a5d`.

Rule **Cancelling**: Cancelling frees one seat, if any is taken. support-lead asked for new wording.

| Before | Action | After |
| --- | --- | --- |
| 0 of 2 taken | `cancel` | 0 of 2 taken |
| 1 of 2 taken | `cancel` | 0 of 2 taken |
| 2 of 2 taken | `cancel` | 1 of 2 taken |

## SC-001

> A booking is confirmed within two seconds.

Status: not a rule: a speed target, measured in the running service. Stamp `ab9211b6ee7bc27a`.

## What the spec doesn't say

Every situation the search reached (6) falls under a rule.
