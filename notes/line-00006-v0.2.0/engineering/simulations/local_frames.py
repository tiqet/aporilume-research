"""Unit-speed directed line: choose a maximum tuple in the local queue."""


def priority(tick, edge, release, destination):
    """Use synchronized ticks, consecutive edge indices and immutable packet data."""
    row = tick - edge
    stamp = release - destination
    width = 1
    while row // width - stamp // width >= 3:
        width *= 2
    width //= 2
    return width, -(stamp // width) if width else 0, destination
