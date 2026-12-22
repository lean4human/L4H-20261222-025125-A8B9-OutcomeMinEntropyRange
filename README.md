# Range and equality cases for outcome min-entropy

## Original statement

For any nonempty finite outcome type with a nonnegative probability mass function summing to one, its min-entropy lies between zero and the base-two logarithm of the number of outcomes. It is zero exactly when an outcome has probability one, and takes the upper bound exactly for the uniform distribution. In particular the two- and three-time binary ranges are zero to two and zero to three bits.

## Source or original work

Francesco Carli, Dario Melegari, Paolo Solinas, Three-Time Predictability and Quantum Random Number Generators, arXiv:2612.31219v1 (December 18, 2026). Page 6, Section IV.A, Equations (16) and (17) and the range paragraphs.

## Definitions and assumptions

The nonempty finite outcome type is arbitrary. The maximum probability is the finite supremum of the normalized nonnegative mass function. Min-entropy is its negative base-two logarithm.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Section IV. A tight bound on three-time min-entropy

https://arxiv.org/pdf/2612.31219v1

Paper 6b298be0003f8976b915f552 / 24 / min-entropy

SHA-256: 2f7be92622ad8f72ddd62ba5bd707d07142ae897d0eb6dd69e9c339e865243e0

Page 6, Section IV.A, Equations (16) and (17) and the range paragraphs

This quantity lies between 0 and 3 bits per sequence, with the upper bound reached by a uniform distribution over the eight possible strings.
