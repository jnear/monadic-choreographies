# Lean formalization of Chapter 5

This directory formalizes the minimal higher-order language of Chapter 5. It uses Lean 4 with no other dependencies.

Read these files, in this order:

1. `Choreo/Language.lean` has all of the definitions.
2. `Choreo/Theorems.lean` has the theorem statements.

`Choreo/Proofs.lean` has the proofs, which Lean checks. You don't need to read it.

To check everything, run `lake build` in this directory.

## Paper to Lean

| Paper | Lean |
|---|---|
| values, actions, choreographies | `Val`, `Act`, `Chor` |
| $C \xrightarrow{\ell} C'$ | `Step C l C'` |
| local values, prefixes, local programs | `LVal`, `Pre`, `Proc` |
| $P \xrightarrow{\ell}_r P'$ | `Local r P l P'` |
| $N \xrightarrow{\ell} N'$ | `N.Step l N'` |
| $[\![C]\!]_r$ and $[\![C]\!]$ | `C.proj r` and `C.net` |
| $\Gamma; R \vdash C : T$ | `ChorTy Γ R C T` |
| $\Gamma; R \Vdash C : T$ | `RunTy Γ R C T` |
| $\mathrm{WF}(C)$ | `Inv C`, in `Proofs.lean` |
| derived bind | `C₁.andThen C₂` |
| $\langle S : K\rangle\,D$ as the target of a step | `.pending S K D` |
| $C[u/x]$ | `C.sub (u .: .var)` |

The rules have the same names in the paper and in Lean, except that Local and Cast are `Step.op` and `Step.cond`, and N-Local is `Local.op`.

The paper uses named variables. The Lean code uses de Bruijn indices, where `var 0` is the most recently bound variable. Sets of roles are lists.
