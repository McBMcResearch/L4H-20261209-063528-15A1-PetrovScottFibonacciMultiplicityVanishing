import Mathlib.Combinatorics.Enumerative.Composition
import Mathlib.Order.Partition.Finpartition

open scoped Classical

/-- The source's words of weight n, using its existing List Nat carrier. -/
def YF (n : ℕ) (w : List ℕ) : Prop :=
  (∀ a : ℕ, a ∈ w → a = 1 ∨ a = 2) ∧ w.sum = n

/-- Inverse of the ribbon-row composition on its stated domain.
The one-row ribbon is the all-ones word; interior rows contribute a-2 ones. -/
def Fib (c : List ℕ) : List ℕ :=
  if c.length ≤ 1 then List.replicate (c.headD 0) 1
  else List.replicate (c.headD 0 - 1) 1 ++
    (List.range (c.length - 1)).flatMap (fun j =>
      [2] ++ List.replicate (c[j+1]! - (if j+2 = c.length then 1 else 2)) 1)

/-- Definition 8.12, A, with one-based source coordinates shifted in the list. -/
def splitA (k : List ℕ) : List ℕ :=
  let m := k.length
  let p := m / 2
  if m ≤ 2 then k
  else if m = 3 then [k[0]!, k[1]! + k[2]!]
  else [k[0]!] ++
    (List.range (p-1)).map (fun j => k[2*j+1]! + k[2*j+2]!) ++
    [if m % 2 = 0 then k[2*p-1]! else k[2*p-1]! + k[2*p]!]

/-- Definition 8.12, B, with the odd-length sum including the final odd-indexed part.
This preserves the weight as required by the definition and by Figure 8. -/
def splitB (k : List ℕ) : List ℕ :=
  let m := k.length
  let p := m / 2
  if m ≤ 2 then k
  else if m = 3 then [k[0]! + k[2]!, k[1]!]
  else [1 + ((List.range ((m + 1) / 2)).map (fun j => k[2*j]!)).sum - p] ++
    (List.range (p-1)).map (fun j => 1 + k[2*j+1]!) ++ [k[2*p-1]!]

/-- Consecutive elements of a block, hence an arc in the source drawing. -/
def Arc {n : ℕ} (pi : Finpartition (Finset.univ : Finset (Fin n)))
    (a b : Fin n) : Prop :=
  a < b ∧ ∃ block ∈ pi.parts, a ∈ block ∧ b ∈ block ∧
    ∀ c ∈ block, ¬ (a < c ∧ c < b)

/-- Source noncrossing: no pair of arcs with interleaved endpoints. -/
def IsNoncrossing {n : ℕ} (pi : Finpartition (Finset.univ : Finset (Fin n))) : Prop :=
  ∀ a b c d : Fin n, Arc pi a b → Arc pi c d → ¬ (a < c ∧ c < b ∧ b < d)

/-- Active arcs immediately before i, represented by their left endpoints. -/
noncomputable def Gamma {n : ℕ} (pi : Finpartition (Finset.univ : Finset (Fin n)))
    (i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun a => ∃ b : Fin n, Arc pi a b ∧ a < i ∧ i ≤ b)

/-- Position, starting at one, of i's predecessor in the increasing active set.
The value is zero when i has no predecessor; g uses only non-first elements. -/
noncomputable def gamma {n : ℕ} (pi : Finpartition (Finset.univ : Finset (Fin n)))
    (i : Fin n) : ℕ :=
  ((Gamma pi i).filter (fun a => ∃ b : Fin n, Arc pi b i ∧ a ≤ b)).card

/-- Equation (8.1), ell_k. -/
noncomputable def ell {n : ℕ} (pi : Finpartition (Finset.univ : Finset (Fin n))) (k : ℕ) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => (Gamma pi i).card = k)).card

/-- Equation (8.1), g_k: closers or transients whose predecessor has rank k. -/
noncomputable def g {n : ℕ} (pi : Finpartition (Finset.univ : Finset (Fin n))) (k : ℕ) : ℕ :=
  (Finset.univ.filter (fun i : Fin n =>
    (∃ a : Fin n, Arc pi a i) ∧ gamma pi i = k)).card

/-- Maximum occupied level; n is positive in the target. -/
noncomputable def peak {n : ℕ} (pi : Finpartition (Finset.univ : Finset (Fin n))) : ℕ :=
  Finset.univ.sup (fun i : Fin n => (Gamma pi i).card)

/-- Definition 8.16, with precisely the optional final zero deleted. -/
noncomputable def z {n : ℕ} (pi : Finpartition (Finset.univ : Finset (Fin n))) : List ℕ :=
  let p := peak pi
  let zs := ell pi 0 :: (List.range p).flatMap (fun j =>
    [g pi (j+1), ell pi (j+1) - g pi (j+1)])
  if ell pi p = g pi p then zs.dropLast else zs

/-- Corollary 8.20: count the noncrossing partitions with composition k. -/
noncomputable def multiplicity (n : ℕ) (k : List ℕ) : ℕ :=
  (Finset.univ.filter (fun pi : Finpartition (Finset.univ : Finset (Fin n)) =>
    IsNoncrossing pi ∧ z pi = k)).card

/-- Definition 8.21: the unique matching composition, or zero.
The row and column indices of the matrix both have weight n. -/
noncomputable def matrixEntry (n : ℕ) (u v : List ℕ) : ℕ :=
  if h : ∃ k : Composition n, u = Fib (splitA k.blocks) ∧ v = Fib (splitB k.blocks)
  then multiplicity n (Classical.choose h).blocks
  else 0

/-- The numbers of consecutive ones before, between and after the twos.
The initial run and the runs immediately after twos may be empty. -/
def oneRuns : List ℕ → List ℕ
  | [] => [0]
  | 2 :: rest => 0 :: oneRuns rest
  | _ :: rest =>
      let runs := oneRuns rest
      (runs.headD 0 + 1) :: runs.tail

/-- Problem 8.23, vanishing subquestion. Run zero is before the first two. -/
def wishpool_target_prop : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ u v : List ℕ, YF n u → YF n v →
    (matrixEntry n u v = 0 ↔
      u.count 2 ≠ v.count 2 ∨
        ∃ j : ℕ, 1 ≤ j ∧ j ≤ u.count 2 ∧ j ≤ v.count 2 ∧
          (oneRuns u)[j]! < (oneRuns v)[j]!)
