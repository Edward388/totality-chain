/-
  lang/ListCount — T51 / G4 (b1) at all n, (sw4) counting tool: **if T : O² → O² is a bijection (inverse S) carrying a
  form Q to a standard form (Q (T s) = std s), every solution of std s = k occurs once in the list L, every entry of L
  solves std s = k and T maps L into the box of radius B, then #{v ∈ box4 B : Q v = k} = |L|**:
  [Q v = k] = Σ_{s ∈ L} δ(v, T s) pointwise, then swap the sums (BijCount.count_box4).
    AllL, ind, delta_T, sum_zero, point, box_sum, count
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.BijCount
import lib.RingTac

namespace ListCount

open DetChain YMChain FiniteRecChain BijCount

local notation "Z" => LibInt.intR

/-- every entry of a list satisfies P. -/
def AllL (P : P4 → Prop) : List P4 → Prop
  | [] => True
  | a :: l => P a ∧ AllL P l

/-- the indicator [Q v = k]. -/
def ind (Q : P4 → Int) (k : Int) (v : P4) : Int := if Q v = k then (Z).one else (Z).zero

theorem delta_T (T S : P4 → P4) (hST : ∀ s, S (T s) = s) (hTS : ∀ v, T (S v) = v) (v s : P4) :
    delta Z v (T s) = delta Z (S v) s := by
  unfold delta
  by_cases h : v = T s
  · rw [ite_pos' _ _ h, ite_pos' _ _ (show S v = s by rw [h, hST])]
  · rw [ite_neg' _ _ h, ite_neg' _ _ (fun h' => h (by rw [← h', hTS]))]

theorem sum_zero (T : P4 → P4) (std Q : P4 → Int) (k : Int) (hQ : ∀ s, Q (T s) = std s) (v : P4)
    (hv : ¬ Q v = k) : ∀ L : List P4, AllL (fun s => std s = k) L → sumK Z (fun s => delta Z v (T s)) L = (Z).zero
  | [], _ => rfl
  | s :: L, ⟨h1, h2⟩ => by
    show (Z).add (delta Z v (T s)) (sumK Z (fun s => delta Z v (T s)) L) = (Z).zero
    rw [sum_zero T std Q k hQ v hv L h2]
    have hne : ¬ v = T s := fun e => hv (by rw [e, hQ, h1])
    unfold delta
    rw [ite_neg' _ _ hne]
    lib_ring

/-- **[Q v = k] = Σ_{s ∈ L} δ(v, T s).** -/
theorem point (Q std : P4 → Int) (T S : P4 → P4) (hST : ∀ s, S (T s) = s) (hTS : ∀ v, T (S v) = v)
    (hQ : ∀ s, Q (T s) = std s) (k : Int) (L : List P4)
    (hL1 : ∀ s, std s = k → sumK Z (fun s' => delta Z s s') L = (Z).one)
    (hL2 : AllL (fun s => std s = k) L) (v : P4) :
    ind Q k v = sumK Z (fun s => delta Z v (T s)) L := by
  unfold ind
  by_cases h : Q v = k
  · rw [ite_pos' _ _ h, sumK_ext Z _ _ (fun s => delta_T T S hST hTS v s) L]
    exact (hL1 (S v) (by rw [← hQ, hTS]; exact h)).symm
  · rw [ite_neg' _ _ h]
    exact (sum_zero T std Q k hQ v h L hL2).symm

theorem box_sum (T : P4 → P4) (B : Nat) : ∀ L : List P4, AllL (fun s => inB B (T s)) L →
    sumK Z (fun s => sumK Z (fun v => delta Z v (T s)) (box4 B)) L = sumK Z (fun _ => (Z).one) L
  | [], _ => rfl
  | s :: L, ⟨h1, h2⟩ => by
    show (Z).add (sumK Z (fun v => delta Z v (T s)) (box4 B)) (sumK Z (fun s => sumK Z (fun v => delta Z v (T s)) (box4 B)) L)
      = (Z).add (Z).one (sumK Z (fun _ => (Z).one) L)
    rw [count_box4 (T s) B h1, box_sum T B L h2]

/-- **#{v ∈ box4 B : Q v = k} = |L|.** -/
theorem count (Q std : P4 → Int) (T S : P4 → P4) (hST : ∀ s, S (T s) = s) (hTS : ∀ v, T (S v) = v)
    (hQ : ∀ s, Q (T s) = std s) (k : Int) (L : List P4)
    (hL1 : ∀ s, std s = k → sumK Z (fun s' => delta Z s s') L = (Z).one)
    (hL2 : AllL (fun s => std s = k) L) (B : Nat) (hB : AllL (fun s => inB B (T s)) L) :
    sumK Z (ind Q k) (box4 B) = sumK Z (fun _ => (Z).one) L := by
  rw [sumK_ext Z _ _ (point Q std T S hST hTS hQ k L hL1 hL2) (box4 B)]
  exact (sumK_swap Z (fun v s => delta Z v (T s)) L (box4 B)).trans (box_sum T B L hB)

end ListCount

#print axioms ListCount.AllL
#print axioms ListCount.ind
#print axioms ListCount.delta_T
#print axioms ListCount.sum_zero
#print axioms ListCount.point
#print axioms ListCount.box_sum
#print axioms ListCount.count
