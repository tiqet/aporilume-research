from fractions import Fraction as F


def schur(matrix, selected, scales):
    # Input is diag(sqrt(scales)) K diag(sqrt(scales)). Undo scaling on output.
    a = [row[:] for row in matrix]
    active = set(range(len(a)))
    det = F(1)
    for i in selected:
        active.remove(i)
        assert a[i][i]>0
        det *= a[i][i]/scales[i]
        for j in active:
            ratio = a[j][i]/a[i][i]
            for l in active:
                a[j][l] -= ratio*a[i][l]
    return det,sum(a[i][i]/scales[i] for i in active)
