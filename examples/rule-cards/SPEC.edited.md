# Feature specification: two-seat booking

A neutral feature spec in the usual shape: user stories with acceptance
scenarios, then numbered requirements. `Seats.lean` states each rule's
requirements with the stamp of the text it was written from.

## User scenarios

### User Story 1 - Book a seat (Priority: P1)

**Acceptance scenarios**:

1. **Given** one seat is free, **When** a customer books, **Then** one more seat is taken.
2. **Given** both seats are taken, **When** a customer books, **Then** nothing changes.

### User Story 2 - Cancel (Priority: P2)

**Acceptance scenarios**:

1. **Given** a seat is taken, **When** a customer cancels, **Then** one seat is freed.

## Requirements

- **FR-001**: Booking MUST take exactly one seat while a seat is free.
- **FR-002**: Booking when both seats are taken MUST add the customer to a waiting list.
- **FR-003**: Cancelling MUST free one seat, if any is taken.
- **SC-001**: A booking is confirmed within two seconds.
