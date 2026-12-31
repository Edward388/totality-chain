/-
  lib/CharOrth.lean — T46 shared library, cycle 89: orthogonality of order-N characters Σ_{x≠0} χ(x) = 0 (ζ ≠ 1).

    onehot_of_dist          element z of a duplicate-free list: Σ_x [x = z] = 1 (element type arbitrary, values in a commutative ring)
    sum_dist_eq             two duplicate-free lists with the same elements have equal sums
    gS ζ n                  ζ^{n−1} + … + ζ + 1
    gS_zero                 in an integral domain, ζ^N = 1, ζ ≠ 1 ⇒ gS ζ N = 0
    sum_chi_pl              Σ_{j<N} χ(g^j) = gS ζ N
    char_orth               U = duplicate-free list of all nonzero elements (|U| = N), g a primitive root: Σ_{x∈U} ζ^(log x) = 0
  (The sum of a character of order N ∣ p − 1 on 𝔽_p is 0: first step toward Jacobi/Gauss sum computations. For agent3 LANGLANDS "Jacobi sums — needs the Gauss-sum
   machinery", agent2 HODGE "Gauss sums of".)

  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.DLog

namespace LibCharOrth
open DetChain LibRing LibSum LibSemi LibLegSum LibOrd LibPoly LibPrimGen LibDLog

variable {A : Type} [DecidableEq A] {L : Type} (K : CRing L)

theorem onehot_of_dist (z : A) : ∀ l : List A, Dist l → z ∈ l → OneHotK (toSemi K) l z
  | [], _, h => nomatch h
  | a :: l, ⟨h1, h2⟩, hz => by
    unfold OneHotK
    show K.add (indK (toSemi K) (decide (a = z))) (sum (toSemi K) (fun x => indK (toSemi K) (decide (x = z))) l) = K.one
    cases hd : decide (a = z) with
    | true =>
      have e : a = z := of_decide_eq_true hd
      have : sum (toSemi K) (fun x => indK (toSemi K) (decide (x = z))) l = K.zero := by
        rw [sum_ext_mem (toSemi K) _ (fun _ => K.zero) l (fun x hx => by
          rw [decide_eq_false (fun h => h1 x hx (h.trans e.symm))]; rfl)]
        exact sum_zero (toSemi K) l
      rw [this]; show K.add K.one K.zero = K.one; lib_ring
    | false =>
      have e : a ≠ z := fun h => by rw [decide_eq_true h] at hd; exact Bool.noConfusion hd
      cases hz with
      | head => exact absurd rfl e
      | tail _ hz' =>
        have := onehot_of_dist z l h2 hz'
        unfold OneHotK at this
        rw [this]; show K.add K.zero K.one = K.one; lib_ring

/-- **Sums over two duplicate-free lists with the same elements are equal.** -/
theorem sum_dist_eq (f : A → L) (l m : List A) (hl : Dist l) (hm : Dist m)
    (hlm : ∀ x, x ∈ l → x ∈ m) (hml : ∀ x, x ∈ m → x ∈ l) :
    sum (toSemi K) f l = sum (toSemi K) f m := by
  have e1 : sum (toSemi K) f l
      = sum (toSemi K) (fun x => sum (toSemi K) (fun y => K.mul (indK (toSemi K) (decide (y = x))) (f y)) m) l := by
    apply sum_ext_mem (toSemi K)
    intro x hx
    exact (pickK (toSemi K) m x (onehot_of_dist K x m hm (hlm x hx)) f).symm
  rw [e1, sum_swap]
  apply sum_ext_mem (toSemi K)
  intro y hy
  have e2 : sum (toSemi K) (fun x => K.mul (indK (toSemi K) (decide (y = x))) (f y)) l
      = sum (toSemi K) (fun x => K.mul (indK (toSemi K) (decide (x = y))) (f y)) l := by
    apply sum_ext (toSemi K); intro x
    rw [LibGS.decide_congr (p := y = x) (q := x = y) (fun e => e.symm) (fun e => e.symm)]
  rw [e2]
  show sum (toSemi K) (fun x => (toSemi K).mul (indK (toSemi K) (decide (x = y))) (f y)) l = f y
  rw [← sum_mul (toSemi K) (f y)]
  have := onehot_of_dist K y l hl (hml y hy)
  unfold OneHotK at this
  rw [this]; show K.mul K.one (f y) = f y; lib_ring

/-- ζ^{n−1} + … + 1. -/
def gS (ζ : L) : Nat → L
  | 0 => K.zero
  | n + 1 => K.add (LibRing.pw K ζ n) (gS ζ n)

theorem geom (ζ : L) : ∀ n, K.mul (K.add ζ (K.neg K.one)) (gS K ζ n) = K.add (LibRing.pw K ζ n) (K.neg K.one)
  | 0 => by show K.mul _ K.zero = K.add K.one (K.neg K.one); lib_ring
  | n + 1 => by
    show K.mul (K.add ζ (K.neg K.one)) (K.add (LibRing.pw K ζ n) (gS K ζ n)) = K.add (K.mul (LibRing.pw K ζ n) ζ) (K.neg K.one)
    have h := geom ζ n
    calc K.mul (K.add ζ (K.neg K.one)) (K.add (LibRing.pw K ζ n) (gS K ζ n))
        = K.add (K.mul (K.add ζ (K.neg K.one)) (LibRing.pw K ζ n)) (K.mul (K.add ζ (K.neg K.one)) (gS K ζ n)) := by lib_ring
      _ = K.add (K.mul (K.add ζ (K.neg K.one)) (LibRing.pw K ζ n)) (K.add (LibRing.pw K ζ n) (K.neg K.one)) := by rw [h]
      _ = _ := by lib_ring

/-- **In an integral domain, ζ^N = 1, ζ ≠ 1 ⇒ 1 + ζ + … + ζ^{N−1} = 0.** -/
theorem gS_zero (hK : NoZD K) (ζ : L) (N : Nat) (hN : LibRing.pw K ζ N = K.one) (h1 : ζ ≠ K.one) : gS K ζ N = K.zero := by
  have h := geom K ζ N
  rw [hN, show K.add K.one (K.neg K.one) = K.zero by lib_ring] at h
  apply LibVieta.cancel_left K hK _ _ _ h
  intro e
  apply h1
  calc ζ = K.add (K.add ζ (K.neg K.one)) K.one := by lib_ring
    _ = K.add K.zero K.one := by rw [e]
    _ = K.one := by lib_ring

variable {R : Type} [DecidableEq R] (F : CRing R) (hF : NoZD F)

include hF in
/-- Σ_{j<n} χ(g^j) = gS ζ n  (n ≤ N). -/
theorem sum_chi_pl {g : R} {N : Nat} (hg : g ≠ F.zero) (ho : IsOrd (toSemi F) g N) (ζ : L) :
    ∀ n, n ≤ N → sum (toSemi K) (chi F K g N ζ) (pl F g n) = gS K ζ n
  | 0, _ => rfl
  | n + 1, hn => by
    have hnN : n < N := Nat.lt_of_lt_of_le (Nat.lt_succ_self n) hn
    show K.add (chi F K g N ζ (LibRing.pw F g n)) (sum (toSemi K) (chi F K g N ζ) (pl F g n))
      = K.add (LibRing.pw K ζ n) (gS K ζ n)
    rw [sum_chi_pl hg ho ζ n (Nat.le_of_lt hnN)]
    have ⟨e, lt⟩ := dlog_spec F g N (LibRing.pw F g n) ⟨n, hnN, rfl⟩
    have : dlog F g N (LibRing.pw F g n) = n := pw_inj F hF hg ho lt hnN e
    unfold chi; rw [this]

include hF in
/-- **Orthogonality of characters.** -/
theorem char_orth (hK : NoZD K) {g : R} {N : Nat} (hg : g ≠ F.zero) (ho : IsOrd (toSemi F) g N)
    (U : List R) (hU : Dist U) (hlen : U.length = N) (hall : ∀ x, x ≠ F.zero → x ∈ U) (hnz : ∀ x, x ∈ U → x ≠ F.zero)
    (ζ : L) (hN : LibRing.pw K ζ N = K.one) (h1 : ζ ≠ K.one) :
    sum (toSemi K) (chi F K g N ζ) U = K.zero := by
  rw [sum_dist_eq K _ U (pl F g N) hU (dist_pl F hF hg ho N (Nat.le_refl N))
    (fun x hx => by
      obtain ⟨j, hj, e⟩ := gen_all F hF hg ho U hlen hall x (hnz x hx)
      rw [← e]
      have : ∀ n, j < n → LibRing.pw F g j ∈ pl F g n := by
        intro n
        induction n with
        | zero => intro h; exact absurd h (Nat.not_lt_zero j)
        | succ n ih =>
          intro h
          cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with
          | inl hl => exact List.Mem.tail _ (ih hl)
          | inr he => rw [he]; exact List.Mem.head _
      exact this N hj)
    (fun x hx => by obtain ⟨j, _, rfl⟩ := mem_pl F g hx; exact hall _ (pw_ne F hF g hg j)),
    sum_chi_pl K F hF hg ho ζ N (Nat.le_refl N)]
  exact gS_zero K hK ζ N hN h1

end LibCharOrth

#print axioms LibCharOrth.sum_dist_eq
#print axioms LibCharOrth.gS_zero
#print axioms LibCharOrth.char_orth

#print axioms LibCharOrth.onehot_of_dist
#print axioms LibCharOrth.geom
#print axioms LibCharOrth.sum_chi_pl
