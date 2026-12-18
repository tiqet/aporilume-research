"""Untimed reconstruction of the eligible-prefix veto and its memoized variant."""
from heapq import heappop
from .certified44 import Scheduler, width
from .guard40 import remove


class VetoScheduler(Scheduler):
    def __init__(self, name, edge, slot, counts):
        super().__init__('Peak', edge, slot, counts)
        self.memo = name == 'Memo'

    def pop(self, tick):
        assert self.counts is not None
        heap = self.heap
        raw, _, d = heap[0]
        if len(heap) == 1 or d == self.peak:
            return heappop(heap)[1]
        u, a = tick//self.slot-self.edge, raw//self.slot
        if u//self.b0-a//self.b0 < 2:
            self.counts[1] += 1
            return heappop(heap)[1]
        self.counts[2] += 1
        w = width(u, a)
        if not w or u//w-a//w != 2:
            return heappop(heap)[1]
        limit = (a//w+1)*w*self.slot
        low, high = a+d-self.edge, a
        best = n = 0
        stack = [0]
        while stack:
            j = stack.pop()
            x = heap[j]
            self.counts[3] += int(j != 0)
            if x[0] >= limit:
                continue
            n += 1
            stamp = x[0]//self.slot
            low, high = min(low, stamp+x[2]-self.edge), max(high, stamp)
            h = n-1+low-high
            if self.memo and h > self.lower:
                self.lower = h
                self.b0 = 1 << (h-1).bit_length()
            if h > w:
                self.counts[4] += 1
                return heappop(heap)[1]
            if (-x[2], x) < (-heap[best][2], heap[best]):
                best = j
            for child in (2*j+1, 2*j+2):
                if child < len(heap):
                    stack.append(child)
        return remove(heap, best)[1]
