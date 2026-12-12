/-
  lang/Mult32 — T47/T50, cycle 583: **the 32a eta coefficients are multiplicative at every pair of coprime odd m, n**:
    [q^(mn)]η(4z)²η(8z)² = [q^m]·[q^n]   (m, n odd, gcd(m, n) = 1),
  from c_(mn) = c_m c_n (HeckeEuler.mult2) and Im c_n = 0 (b ↦ −b permutes the primary elements of norm n).

    zl_neg, pd_conj, im_c     Σ over zl is symmetric; PD n (a, −b) ⇔ PD n (a, b); Im c_n = 0
    eta32_mult
  Lean 4 core only, proofs by hand (lib_ring, lib_int), no axioms.
-/
import lang.Ap32
import lang.HeckeEuler

namespace Hecke32

open DetChain YMChain FiniteRecChain HeckeMult GaussEuclid GaussUnique GaussInt LibGcd

theorem zl_neg (g : Int → Int) : ∀ N, sumK Z g (zl N) = sumK Z (fun b => g (-b)) (zl N)
  | 0 => by show Z.add (g 0) Z.zero = Z.add (g (-0)) Z.zero; rfl
  | N + 1 => by
    show sumK Z g (zl N ++ [Int.ofNat (N + 1), Int.negSucc N]) = sumK Z (fun b => g (-b)) (zl N ++ [Int.ofNat (N + 1), Int.negSucc N])
    rw [sumK_append, sumK_append, zl_neg g N]
    show Z.add _ (Z.add (g (Int.ofNat (N + 1))) (Z.add (g (Int.negSucc N)) Z.zero)) =
      Z.add _ (Z.add (g (-Int.ofNat (N + 1))) (Z.add (g (-Int.negSucc N)) Z.zero))
    rw [show -Int.ofNat (N + 1) = Int.negSucc N from rfl, show -Int.negSucc N = Int.ofNat (N + 1) from rfl]
    lib_ring

theorem prim_conj (a b : Int) (h : Prim (a, b)) : Prim (a, -b) := by
  obtain ⟨⟨c, hc⟩, ⟨e, he⟩⟩ := h
  have hb : b = 2 * c := hc
  refine ⟨⟨-c, by show -b = 2 * -c; rw [hb]; lib_int⟩, ⟨e - c, ?_⟩⟩
  show a + -b - 1 = 4 * (e - c)
  have he' : a + b - 1 = 4 * e := he
  calc a + -b - 1 = (a + b - 1) - 2 * b := by lib_int
    _ = _ := by rw [he', hb]; lib_int

theorem pd_conj (n : Nat) (a b : Int) (h : PD n (a, b)) : PD n (a, -b) :=
  ⟨(show a * a + -b * -b = a * a + b * b by lib_int).trans h.1, prim_conj a b h.2⟩

theorem snd_I (n : Nat) (z : Int × Int) : ((Cyclo4.cyc4 Z).mul (I n z) z).2 = if PD n z then z.2 else 0 := by
  by_cases h : PD n z
  · rw [I_pos n z h, ite_pos' _ _ h]; show Z.add (Z.mul Z.one z.2) (Z.mul Z.zero z.1) = z.2; lib_ring
  · rw [I_neg n z h, ite_neg' _ _ h]; show Z.add (Z.mul Z.zero z.2) (Z.mul Z.zero z.1) = Z.zero; lib_ring

theorem snd_sumK {A : Type} (f : A → Int × Int) : ∀ l : List A, (sumK (Cyclo4.cyc4 Z) f l).2 = sumK Z (fun a => (f a).2) l
  | [] => rfl
  | a :: l => by
    show Z.add (f a).2 (sumK (Cyclo4.cyc4 Z) f l).2 = Z.add (f a).2 (sumK Z (fun a => (f a).2) l)
    rw [snd_sumK f l]

/-- **Im c_n = 0.** -/
theorem im_c (n : Nat) : (c n).2 = 0 := by
  have h1 : (c n).2 = sumK Z (fun a => sumK Z (fun b => if PD n (a, b) then b else 0) (zl n)) (zl n) := by
    show (sumK (Cyclo4.cyc4 Z) _ (box n)).2 = _
    rw [snd_sumK]
    unfold box; rw [sumK_pairs]
    exact sumK_ext Z _ _ (fun a => sumK_ext Z _ _ (fun b => snd_I n (a, b)) _) _
  have h2 : ∀ a, sumK Z (fun b => if PD n (a, b) then b else 0) (zl n) = -sumK Z (fun b => if PD n (a, b) then b else 0) (zl n) := by
    intro a
    have hs := zl_neg (fun b => if PD n (a, b) then b else 0) n
    have hneg : ∀ b, (if PD n (a, -b) then -b else (0 : Int)) = -(if PD n (a, b) then b else 0) := fun b => by
      by_cases h : PD n (a, b)
      · rw [ite_pos' _ _ (pd_conj n a b h), ite_pos' _ _ h]
      · have h' : ¬ PD n (a, -b) := fun e => h (by have := pd_conj n a (-b) e; rw [show - -b = b by lib_int] at this; exact this)
        rw [ite_neg' _ _ h', ite_neg' _ _ h]; rfl
    rw [sumK_ext Z _ _ hneg] at hs
    have hs' : sumK Z (fun b => if PD n (a, b) then b else 0) (zl n) = sumK Z (fun b => Z.neg (if PD n (a, b) then b else 0)) (zl n) := hs
    rw [CMInert.sum_neg_fun Z (fun b => if PD n (a, b) then b else 0)] at hs'
    exact hs'
  rw [h1]
  have h3 : ∀ a, sumK Z (fun b => if PD n (a, b) then b else 0) (zl n) = 0 := fun a => by
    have := h2 a
    generalize sumK Z (fun b => if PD n (a, b) then b else 0) (zl n) = S at this
    exact two_cancel S 0 (by calc 2 * S = S + S := by lib_int
      _ = -S + S := by rw [← this]
      _ = 2 * 0 := by lib_int)
  rw [sumK_ext Z _ (fun _ => Z.zero) h3]
  exact HeckePrime.zsumR Z _

/-- **Multiplicativity of the 32a coefficients.** -/
theorem eta32_mult (m n : Nat) (hm : HeckeEuler.Odd' m) (hn : HeckeEuler.Odd' n) (hc : HeckeEuler.Cop m n) :
    etaC (m * n) = etaC m * etaC n := by
  rw [etaC_c, etaC_c, etaC_c, HeckeEuler.mult2 m n hm hn hc]
  show Z.add (Z.mul (c m).1 (c n).1) (Z.neg (Z.mul (c m).2 (c n).2)) = (c m).1 * (c n).1
  rw [im_c, im_c]; show (c m).1 * (c n).1 + -(0 * 0) = (c m).1 * (c n).1; lib_int

end Hecke32

#print axioms Hecke32.zl_neg
#print axioms Hecke32.prim_conj
#print axioms Hecke32.pd_conj
#print axioms Hecke32.snd_I
#print axioms Hecke32.snd_sumK
#print axioms Hecke32.im_c
#print axioms Hecke32.eta32_mult
