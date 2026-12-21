/-
  lib/PtDeg.lean — T46 shared library: degrees in the polynomial ring Pt K of lib/PolyCRing. The length of
  a normal form is deg + 1 (0 for the zero polynomial):
    cf_ge                coefficients past the length vanish
    top_of_trim          a normal form of length n+1 has coefficient n ≠ 0
    conv_zero_fn, conv_top, conv_above      the top coefficient of a convolution
    cf_mul_top           top coefficient of a product = product of top coefficients
    len_mul              NoZD: length (f g) = length f + length g − 1 for f, g ≠ 0
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PtRoots

namespace LibPtDeg
open DetChain LibRing LibPoly LibSylvRes LibResCoprime LibPolyNorm LibPolyCRing LibCfRing LibConvAnti

variable {R : Type} [DecidableEq R] (K : CRing R)

omit [DecidableEq R] in
theorem cf_ge : ∀ (l : List R) (j : Nat), l.length ≤ j → cf K l j = K.zero
  | [], _, _ => rfl
  | _ :: _, 0, h => absurd h (Nat.not_succ_le_zero _)
  | _ :: l, j + 1, h => cf_ge l j (Nat.le_of_succ_le_succ h)

theorem top_of_trim : ∀ (l : List R) (n : Nat), trim K l = l → l.length = n + 1 → cf K l n ≠ K.zero
  | [], _, _, hl => absurd hl (Nat.noConfusion)
  | [c], n, h, hl => by
    cases (Nat.succ.inj hl : 0 = n)
    intro hc
    have e : trimC K c (decEq c K.zero) = [c] := (trim_cons_nil K c [] rfl).symm.trans h
    revert e
    cases decEq c K.zero with
    | isTrue _ => intro e; exact absurd (show ([] : List R) = [c] from e) (fun h => nomatch h)
    | isFalse hn => intro _; exact hn hc
  | c :: d :: l, n, h, hl => by
    have hl' : (d :: l).length = n := Nat.succ.inj hl
    cases n with
    | zero => exact absurd hl' (Nat.noConfusion)
    | succ n =>
      have ht : trim K (d :: l) = d :: l := by
        cases hm : trim K (d :: l) with
        | nil =>
          have e := (trim_cons_nil K c (d :: l) hm).symm.trans h
          revert e
          cases decEq c K.zero with
          | isTrue _ => intro e; exact absurd (show ([] : List R) = c :: d :: l from e) (fun h => nomatch h)
          | isFalse _ =>
            intro e
            exact absurd (List.cons.inj (show [c] = c :: d :: l from e)).2 (fun h => nomatch h)
        | cons t ts =>
          have e := (trim_cons_cons K c t (d :: l) ts hm).symm.trans h
          have e2 := (List.cons.inj e).2
          rw [e2]
      exact top_of_trim (d :: l) n ht hl'

omit [DecidableEq R] in
theorem conv_zero_fn : ∀ (T : Nat) (c h : Nat → R), (∀ i, c i = K.zero) → conv K c h T = K.zero
  | 0, c, h, hc => by show K.mul (c 0) (h 0) = K.zero; rw [hc 0]; lib_ring
  | T + 1, c, h, hc => by
    show K.add (K.mul (c 0) (h (T + 1))) (conv K (fun i => c (i + 1)) h T) = K.zero
    rw [hc 0, conv_zero_fn T _ h (fun i => hc (i + 1))]; lib_ring

omit [DecidableEq R] in
theorem conv_top (m : Nat) (h : Nat → R) (hh : ∀ j, m < j → h j = K.zero) :
    ∀ (n : Nat) (c : Nat → R), (∀ i, n < i → c i = K.zero) → conv K c h (m + n) = K.mul (c n) (h m)
  | 0, c, hc => by
    show conv K c h m = K.mul (c 0) (h m)
    cases m with
    | zero => rfl
    | succ k =>
      show K.add (K.mul (c 0) (h (k + 1))) (conv K (fun i => c (i + 1)) h k) = _
      rw [conv_zero_fn K k _ h (fun i => hc (i + 1) (Nat.succ_pos i))]; lib_ring
  | n + 1, c, hc => by
    show K.add (K.mul (c 0) (h (m + n + 1))) (conv K (fun i => c (i + 1)) h (m + n)) = _
    rw [hh (m + n + 1) (Nat.lt_succ_of_le (Nat.le_add_right m n)),
      conv_top m h hh n (fun i => c (i + 1)) (fun i hi => hc (i + 1) (Nat.succ_lt_succ hi))]
    lib_ring

omit [DecidableEq R] in
theorem conv_above (m : Nat) (h : Nat → R) (hh : ∀ j, m < j → h j = K.zero) :
    ∀ (n : Nat) (c : Nat → R) (T : Nat), (∀ i, n < i → c i = K.zero) → m + n < T → conv K c h T = K.zero
  | _, _, 0, _, hT => absurd hT (Nat.not_lt_zero _)
  | 0, c, T + 1, hc, hT => by
    show K.add (K.mul (c 0) (h (T + 1))) (conv K (fun i => c (i + 1)) h T) = K.zero
    rw [hh (T + 1) hT, conv_zero_fn K T _ h (fun i => hc (i + 1) (Nat.succ_pos i))]; lib_ring
  | n + 1, c, T + 1, hc, hT => by
    show K.add (K.mul (c 0) (h (T + 1))) (conv K (fun i => c (i + 1)) h T) = K.zero
    rw [hh (T + 1) (Nat.lt_of_le_of_lt (Nat.le_add_right m (n + 1)) hT),
      conv_above m h hh n (fun i => c (i + 1)) T (fun i hi => hc (i + 1) (Nat.succ_lt_succ hi))
        (Nat.lt_of_succ_lt_succ hT)]
    lib_ring

theorem cf_mul_top (f g : Pt K) (n m : Nat) (hf : f.1.length = n + 1) (hg : g.1.length = m + 1) :
    cf K ((polyR K).mul f g).1 (m + n) = K.mul (cf K f.1 n) (cf K g.1 m) := by
  show cf K (emb K (mulP K f.1 g.1)).1 (m + n) = _
  rw [val_emb, cf_mulP_conv]
  exact conv_top K m _ (fun j hj => cf_ge K g.1 j (by rw [hg]; exact hj)) n _
    (fun i hi => cf_ge K f.1 i (by rw [hf]; exact hi))

theorem cf_mul_above (f g : Pt K) (n m : Nat) (hf : f.1.length = n + 1) (hg : g.1.length = m + 1) (T : Nat)
    (hT : m + n < T) : cf K ((polyR K).mul f g).1 T = K.zero := by
  show cf K (emb K (mulP K f.1 g.1)).1 T = _
  rw [val_emb, cf_mulP_conv]
  exact conv_above K m _ (fun j hj => cf_ge K g.1 j (by rw [hg]; exact hj)) n _ T
    (fun i hi => cf_ge K f.1 i (by rw [hf]; exact hi)) hT

/-- **Length of a product over a ring without zero divisors.** -/
theorem len_mul (hK : NoZD K) (f g : Pt K) (n m : Nat) (hf : f.1.length = n + 1) (hg : g.1.length = m + 1) :
    ((polyR K).mul f g).1.length = m + n + 1 := by
  have htop : cf K ((polyR K).mul f g).1 (m + n) ≠ K.zero := by
    rw [cf_mul_top K f g n m hf hg]
    intro h0
    cases hK _ _ h0 with
    | inl h1 => exact top_of_trim K f.1 n f.2 hf h1
    | inr h1 => exact top_of_trim K g.1 m g.2 hg h1
  cases Nat.lt_or_ge ((polyR K).mul f g).1.length (m + n + 1) with
  | inl hlt => exact absurd (cf_ge K _ (m + n) (Nat.le_of_lt_succ hlt)) htop
  | inr hge =>
    cases Nat.eq_or_lt_of_le hge with
    | inl he => exact he.symm
    | inr hgt =>
      cases hL : ((polyR K).mul f g).1.length with
      | zero => rw [hL] at hgt; exact absurd hgt (Nat.not_lt_zero _)
      | succ k =>
        rw [hL] at hgt
        exact absurd (cf_mul_above K f g n m hf hg k (Nat.lt_of_succ_lt_succ hgt))
          (top_of_trim K _ k ((polyR K).mul f g).2 hL)

end LibPtDeg

#print axioms LibPtDeg.cf_ge
#print axioms LibPtDeg.top_of_trim
#print axioms LibPtDeg.conv_zero_fn
#print axioms LibPtDeg.conv_top
#print axioms LibPtDeg.conv_above
#print axioms LibPtDeg.cf_mul_top
#print axioms LibPtDeg.cf_mul_above
#print axioms LibPtDeg.len_mul
