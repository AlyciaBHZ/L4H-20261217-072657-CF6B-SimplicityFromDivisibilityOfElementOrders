# Can divisibility of element orders force a finite group to be simple?

## Original statement

Let $G$ be a finite group and $S$ a finite simple group. If a bijection $f:G\to S$ satisfies $\operatorname{ord}(x)\mid\operatorname{ord}(f(x))$ for every $x\in G$, must $G$ be simple?

## Source or original work

M. Amiri posed this question in the Kourovka Notebook. The Formal Conjectures authors restate it and record the case of a cyclic target of prime order.

## Definitions and assumptions

The bijection is between the underlying sets. It need not respect multiplication. A simple group is nontrivial and has no proper nontrivial normal subgroup. Cyclic groups of prime order are included.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Formal Conjectures, Kourovka Problem 21.2

https://raw.githubusercontent.com/google-deepmind/formal-conjectures/b0025fa4dbe44b7808a73f494d80f3dece688fa7/FormalConjectures/Kourovka/21_2.lean

File SHA-256: 968372225955890e381f239fa3c28c9f88ca4ebb96795c62a5a426e5ad73af75

Formal Conjectures, Kourovka 21.2, question at lines 33 to 35 and declaration at lines 40 to 45

Let $S$ be a finite simple group, and let $G$ be a finite group for which there exists a
bijection $f:G\to S$ such that $|x|$ divides $|f(x)|$ for all $x\in G$. Must $G$ necessarily be
simple?
