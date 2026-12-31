/-
  lib/PowResFF.lean — T46 shared library, cycle 317 (G5): d-th power residue criterion in finite fields.

  Finite field data (LibFFSum), q − 1 = n + 1 = d·e (d, e ≥ 1):
    partition_len   I duplicate-free, g(U) ⊆ I ⇒ |U| = Σ_{c ∈ I} |{y ∈ U : c = g y}|
    dd              deduplication (building from the back)
    pow_res         x^e = 1 ⇒ ∃ y, y^d = x                     (for d = 2, EulerFF.euler_hard)
    pow_res_conv    y ≠ 0 ⇒ (y^d)^e = 1
  Proof: the elements of the list I of d-th powers (no duplicates) are roots of X^e = 1, and each fibre {y : y^d = c} has ≤ d elements (roots_le), so |I| ≥ e;
  if x is outside I there are e + 1 roots (contradicting roots_le).
  Lean 4 core only, no axioms.
-/
import lib.EulerFF2
import lib.CubicCrit
import lib.FFInst
import lib.NoZDBasics

namespace LibPowRes
open DetChain LibRing LibSum LibSemi LibFFSum LibDist LibPoly LibLegSum LibEulerFF

variable {R : Type} [DecidableEq R]

/-- Deduplication. -/
def dd : List R → List R → List R
  | acc, [] => acc
  | acc, a :: l => cond (memB a acc) (dd acc l) (dd (a :: acc) l)

theorem dd_sup {x : R} : ∀ (l acc : List R), x ∈ acc → x ∈ dd acc l
  | [], _, h => h
  | a :: l, acc, h => by
    show x ∈ cond (memB a acc) (dd acc l) (dd (a :: acc) l)
    cases memB a acc
    · exact dd_sup l (a :: acc) (.tail _ h)
    · exact dd_sup l acc h

theorem dd_cover {x : R} : ∀ (l acc : List R), x ∈ l → x ∈ dd acc l
  | [], _, h => nomatch h
  | a :: l, acc, h => by
    show x ∈ cond (memB a acc) (dd acc l) (dd (a :: acc) l)
    cases h with
    | head =>
      cases hb : memB x acc
      · exact dd_sup l (x :: acc) (.head _)
      · exact dd_sup l acc (mem_of_memB hb)
    | tail _ h' =>
      cases memB a acc
      · exact dd_cover l (a :: acc) h'
      · exact dd_cover l acc h'

theorem dd_sub {x : R} : ∀ (l acc : List R), x ∈ dd acc l → x ∈ acc ∨ x ∈ l
  | [], _, h => Or.inl h
  | a :: l, acc, h => by
    have h0 : x ∈ cond (memB a acc) (dd acc l) (dd (a :: acc) l) := h
    cases hb : memB a acc
    · rw [hb] at h0
      cases dd_sub l (a :: acc) h0 with
      | inl h1 => cases h1 with
        | head => exact Or.inr (.head _)
        | tail _ h2 => exact Or.inl h2
      | inr h1 => exact Or.inr (.tail _ h1)
    · rw [hb] at h0
      cases dd_sub l acc h0 with
      | inl h1 => exact Or.inl h1
      | inr h1 => exact Or.inr (.tail _ h1)

theorem dd_dist : ∀ (l acc : List R), Dist acc → Dist (dd acc l)
  | [], _, h => h
  | a :: l, acc, h => by
    show Dist (cond (memB a acc) (dd acc l) (dd (a :: acc) l))
    cases hb : memB a acc
    · exact dd_dist l (a :: acc) ⟨fun b hb' e => not_mem_of_memB hb (e ▸ hb'), h⟩
    · exact dd_dist l acc h

/-- **Length of a partition.** -/
theorem partition_len (g : R → R) (I : List R) (hI : Dist I) : ∀ U : List R, (∀ y, y ∈ U → g y ∈ I) →
    U.length = sum natS (fun c => (filt (fun y => decide (c = g y)) U).length) I := by
  intro U hU
  have e1 : U.length = sum natS (fun y => sum natS (fun c => indK natS (decide (c = g y))) I) U := by
    have : ∀ V : List R, (∀ y, y ∈ V → g y ∈ I) → V.length = sum natS (fun y => sum natS (fun c => indK natS (decide (c = g y))) I) V := by
      intro V; induction V with
      | nil => intro _; rfl
      | cons y V ih =>
        intro hV
        show V.length + 1 = sum natS (fun c => indK natS (decide (c = g y))) I + _
        rw [ih (fun z hz => hV z (.tail _ hz))]
        have : sum natS (fun c => indK natS (decide (c = g y))) I = 1 :=
          LibCubicCrit.dist_cnt (g y) I hI (hV y (.head _))
        rw [this]; show _ = 1 + _; lib_nat
    exact this U hU
  rw [e1, sum_swap natS]
  apply sum_ext natS; intro c
  exact LibCubicCrit.sum_ind_len (fun y => decide (c = g y)) U

theorem sum_le_const (f : R → Nat) (b : Nat) : ∀ I : List R, (∀ c, c ∈ I → f c ≤ b) → sum natS f I ≤ I.length * b
  | [], _ => Nat.zero_le _
  | c :: I, h => by
    show f c + sum natS f I ≤ (I.length + 1) * b
    rw [show (I.length + 1) * b = b + I.length * b by lib_nat]
    exact Nat.add_le_add (h c (.head _)) (sum_le_const f b I (fun x hx => h x (.tail _ hx)))

section FF
variable (K : CRing R) (hK : NoZD K) (h10 : K.one ≠ K.zero) (els : List R) (hd : Dist els) (hall : ∀ x, x ∈ els) (n : Nat)
  (hlen : els.length = n + 2) (hfer : ∀ x, x ≠ K.zero → pw K x (n + 1) = K.one)

theorem pw_ne (x : R) (hx : x ≠ K.zero) (hK : NoZD K) (h10 : K.one ≠ K.zero) : ∀ k, pw K x k ≠ K.zero
  | 0 => h10
  | k + 1 => LibNoZD.mul_ne K hK (pw_ne x hx hK h10 k) hx

include hfer in
/-- y ≠ 0 ⇒ (y^d)^e = 1 (de = q − 1). -/
theorem pow_res_conv (d e : Nat) (hde : n + 1 = d * e) (y : R) (hy : y ≠ K.zero) : pw K (pw K y d) e = K.one := by
  rw [← LibEuler.pw_mul_r, ← hde]; exact hfer y hy

include hK h10 hd hall hlen hfer in
/-- **d-th power residue criterion.** x^e = 1 ⇒ ∃ y, y^d = x  (n + 1 = (d'+1)(e'+1)). -/
theorem pow_res (d' e' : Nat) (hde : n + 1 = (d' + 1) * (e' + 1)) (x : R) (hx : pw K x (e' + 1) = K.one) :
    ∃ y, pw K y (d' + 1) = x := by
  let U := units K els
  let I := dd [] (U.map (fun y => pw K y (d' + 1)))
  have hI : Dist I := dd_dist _ [] trivial
  have hmemI : ∀ y, y ∈ U → pw K y (d' + 1) ∈ I := fun y hy =>
    dd_cover _ [] (LibFFInst.mem_map_of (fun y => pw K y (d' + 1)) hy)
  have hIform : ∀ c, c ∈ I → ∃ y, y ∈ U ∧ pw K y (d' + 1) = c := fun c hc => by
    cases dd_sub _ [] hc with
    | inl h0 => exact nomatch h0
    | inr h1 => exact mem_map_inv _ h1
  have hIne : ∀ c, c ∈ I → c ≠ K.zero := fun c hc => by
    obtain ⟨y, hy, e⟩ := hIform c hc
    rw [← e]; exact pw_ne K y (units_ne K els hy) hK h10 _
  have hIroot : ∀ c, c ∈ I → pw K c (e' + 1) = K.one := fun c hc => by
    obtain ⟨y, hy, e⟩ := hIform c hc
    rw [← e]; exact pow_res_conv K n hfer (d' + 1) (e' + 1) hde y (units_ne K els hy)
  -- fibre ≤ d
  have hfib : ∀ c, c ∈ I → (filt (fun y => decide (c = pw K y (d' + 1))) U).length ≤ d' + 1 := fun c hc =>
    roots_le K hK d' c (hIne c hc) _ (dist_filt _ (dist_filt _ hd)) (fun y hy => by
      have := (mem_filt hy).2
      exact (of_decide_eq_true this).symm)
  have hpart := partition_len (fun y => pw K y (d' + 1)) I hI U hmemI
  have hU : U.length = n + 1 := len_units K els hd hall n hlen
  have hle : (d' + 1) * (e' + 1) ≤ I.length * (d' + 1) := by
    rw [← hde, ← hU, hpart]; exact sum_le_const _ (d' + 1) I hfib
  have heI : e' + 1 ≤ I.length := Nat.le_of_mul_le_mul_left (by rw [show (d' + 1) * I.length = I.length * (d' + 1) by lib_nat]; exact hle) (Nat.zero_lt_succ d')
  cases hm : memB x I with
  | true =>
    obtain ⟨y, _, e⟩ := hIform x (mem_of_memB hm)
    exact ⟨y, e⟩
  | false =>
    exfalso
    have hD : Dist (x :: I) := ⟨fun b hb e => not_mem_of_memB hm (e ▸ hb), hI⟩
    have := roots_le K hK e' K.one h10 (x :: I) hD (fun z hz => by
      cases hz with
      | head => exact hx
      | tail _ hz' => exact hIroot z hz')
    exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (Nat.lt_succ_of_le heI) this)
end FF

end LibPowRes

#print axioms LibPowRes.dd_dist
#print axioms LibPowRes.partition_len
#print axioms LibPowRes.pow_res_conv
#print axioms LibPowRes.pow_res

#print axioms LibPowRes.dd_sup
#print axioms LibPowRes.dd_cover
#print axioms LibPowRes.dd_sub
#print axioms LibPowRes.sum_le_const
#print axioms LibPowRes.pw_ne
