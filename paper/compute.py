"""Compute the first three positive terms of the shift-one example."""

from math import isqrt
from ouropen_emit import Emitter


def main():
    out = Emitter()
    x, y = 1, 1
    for name in ('first', 'second', 'third'):
        x, y = 2*x + 3*y, x + 2*y
        w = y*y - 1
        out.check(name + '_squares', isqrt(w+1)**2 == w+1 and
                  x*x == 3*w+1 and w > 3)
        if name == 'second':
            out.emit('middleRoot', y, note='Second positive step, root of w plus one')
        else:
            out.emit(name, w, note='Positive Pell term for the pair 1 and 3')
    out.save()


if __name__ == '__main__':
    main()
