# $S_N$ is a maximal quantum subgroup of $S_N^+$ for all $N \geq 6$

This is a sorry-free Lean formalisation of the maximality of the classical permutation group $S_N$ inside the quantum permutation group $S_N^+$.
Its only dependency is Mathlib, and it follows the AI-assisted proof by J.P. McCarthy, announced in [On proof without progress](https://jpmccarthymaths.com/2026/12/13/on-proof-without-progress/).

## Statement

The main theorem is stated in Lean as follows:

```lean
theorem MaxQSub.General.maximal {N : ℕ} {A : Type} [CStarAlgebra A]
    (hN : 6 ≤ N) (M : MagicUnitary N A) (hΔ : M.HasCoproduct) (hS : M.ContainsSym) :
    M.IsClassical ∨ M.IsFull
```

Which corresponds to the following mathematical statement:

$$
\begin{equation}
S_N \leq G \leq S_N^+ \;\Longrightarrow\; G = S_N \;\text{ or }\; G = S_N^+ \qquad \text{for every compact quantum group } G \text{ and all } N \geq 6.
\end{equation}
$$

## Composition

The proof of `MaxQSub.General.maximal` has about **19.500** lines.

| Part | Lines | Share |
|---|---:|---:|
| Statement and definitions | 178 | 1 % |
| *Classical theory*: Haar state, Tannaka–Krein, Catalan dimensions, principal graph, Bigelow–Penneys, Popa, Temperley–Lieb | 7512 | 38 % |
| Old argument of [arXiv:2603.21759v2](https://arxiv.org/abs/2603.21759v2): Thm 7.10 | 2014 | 10 % |
| New argument of [hexagon:2612.01561](https://hexagonmath.org/2612.01561) | 9840 | 50 % |

## Checking

From this directory run `lake build`, then

```sh
printf 'import MaxQSub\n#print axioms MaxQSub.General.maximal\n' | lake env lean --stdin
```

which lists only `propext`, `Classical.choice` and `Quot.sound`.

## Reference

- J.P. McCarthy, *On a virtual object that does not exist*, manuscript v4, hexagon:2612.01561, 13 December 2026, [On proof without progress](https://jpmccarthymaths.com/2026/12/13/on-proof-without-progress/).
