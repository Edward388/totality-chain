/-
  lib/acc/AccSplitW.lean — T46 shared library, P vs NP cell 5' (round 268, wall W37 attack (a): MOD_q targets modulo
  p): the **ω-split** generalising the parity split. Let p = 2h − 1, ω, ω', u integers with ω·ω' ≡ 1 and
  (ω − 1)·u ≡ 1 (mod p) (e.g. ω a q-th root of unity ≢ 1 in F_p). With W(x) = Π_i (x_i ? ω : 1) = ω^{|x|} (wL) and
  shifted degree bounds DegZp (0: ≡ 0; d + 1: DegTp degree ≤ d), every function g on {0,1}^k is A + W·B modulo p with
  DegZp a A and DegZp b B whenever k + 1 ≤ a + b (splitW). For ω = −1 this is the parity split; for ω of order q it is
  the dimension step of Smolensky's MOD_q lower bound.
    cm_of_eq, yW, wL, DegZp, degZ_zero, degZ_ext, degZ_add, lift_tail, degZ_lift, lin0, degZ_lin, degZ_base, splitW
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccFpGates

namespace LibAccSplitW
open LibAccYBasis LibAccYDeg LibAccF3Deg LibAccModOrQ LibAccEwDegOps LibAccFpDeg LibAccFpGates

theorem cm_of_eq {p a b : Int} (e : a = b) : CongM p a b := by rw [e]; exact cm_refl p b

def yW (ω : Int) : Bool → Int
  | false => 1
  | true => ω

/-- W(x) = Π (x_i ? ω : 1). -/
def wL (ω : Int) : List Bool → Int
  | [] => 1
  | c :: x => yW ω c * wL ω x

/-- shifted degree bound modulo p: 0 means ≡ 0, d + 1 means degree ≤ d. -/
def DegZp (p : Int) (k : Nat) : Nat → (List Bool → Int) → Prop
  | 0, f => ∀ x : List Bool, x.length = k → CongM p (f x) 0
  | d + 1, f => DegTp p k d f

theorem degZ_zero (p : Int) (k : Nat) : ∀ d, DegZp p k d (fun _ => 0)
  | 0 => fun _ _ => cm_refl p 0
  | d + 1 => degTp_eqd (Nat.zero_add d) (degTp_mono (degTp_const p k 0) d)

theorem degZ_ext {p : Int} {k : Nat} {f g : List Bool → Int} (h : ∀ x, x.length = k → CongM p (f x) (g x)) :
    ∀ d, DegZp p k d f → DegZp p k d g
  | 0, hf => fun x hx => cm_trans (cm_symm (h x hx)) (hf x hx)
  | _ + 1, hf => degTp_ext h hf

theorem degZ_add {p : Int} {k : Nat} {f g : List Bool → Int} : ∀ d, DegZp p k d f → DegZp p k d g →
    DegZp p k d (fun x => f x + g x)
  | 0, hf, hg => fun x hx => cm_trans (cm_add (hf x hx) (hg x hx)) (cm_of_eq (by show (0 : Int) + 0 = 0; rfl))
  | _ + 1, hf, hg => degTp_add hf hg

/-- lifting a polynomial to one more (leading) variable. -/
theorem lift_tail {p : Int} {k d : Nat} {f : List Bool → Int} (hf : DegTp p k d f) :
    DegTp p (k + 1) d (fun y => f y.tail) := by
  obtain ⟨P, dP, cP⟩ := hf
  refine ⟨(P, zeroP k), ?_, fun y hy => ?_⟩
  · match d, dP with
    | 0, dP => exact ⟨dP, zr_zero k⟩
    | e + 1, dP => exact ⟨dP, zr_deg k e _ (zr_zero k)⟩
  · match y, hy with
    | c :: x, hy =>
      have hl : x.length = k := Nat.succ.inj hy
      show CongM p (evL k P x + yv c * evL k (zeroP k) x) (f x)
      rw [ev_zero]
      have e : evL k P x + yv c * 0 = evL k P x := by generalize evL k P x = a; generalize yv c = v; lib_int
      rw [e]; exact cP x hl

theorem degZ_lift {p : Int} {k : Nat} {f : List Bool → Int} : ∀ d, DegZp p k d f → DegZp p (k + 1) d (fun y => f y.tail)
  | 0, hf => fun y hy => match y, hy with
    | _ :: x, hy => hf x (Nat.succ.inj hy)
  | _ + 1, hf => lift_tail hf

/-- the linear function α + β·x_0 has degree 1 modulo p = 2h − 1. -/
theorem lin0 (h α β : Int) (k : Nat) : DegTp (2 * h - 1) (k + 1) 1 (fun y => α + β * i3 (projB 0 y)) :=
  degTp_add (degTp_eqd (Nat.zero_add 1) (degTp_mono (degTp_const _ (k + 1) α) 1))
    (degTp_eqd (Nat.zero_add 1) (degTp_mul (degTp_const _ (k + 1) β) (degTp_var h (k + 1) 0 (Nat.zero_lt_succ k))))

theorem cm_mul0 {p a b : Int} (h : CongM p b 0) : CongM p (a * b) 0 :=
  cm_trans (cm_mul (cm_refl p a) h) (cm_of_eq (by generalize a = a'; lib_int))

theorem degZ_lin (h α β : Int) {k : Nat} {f : List Bool → Int} : ∀ d, DegZp (2 * h - 1) k (d - 1) f →
    DegZp (2 * h - 1) (k + 1) d (fun y => (α + β * i3 (projB 0 y)) * f y.tail)
  | 0, hf => fun y hy => match y, hy with
    | _ :: x, hy => cm_mul0 (hf x (Nat.succ.inj hy))
  | 1, hf => degTp_ext (fun y hy => match y, hy with
      | _ :: x, hy => cm_symm (cm_mul0 (hf x (Nat.succ.inj hy)))) (degTp_const _ (k + 1) 0)
  | e + 2, hf => degTp_eqd (Nat.add_comm 1 e) (degTp_mul (lin0 h α β k) (lift_tail hf))

theorem degZ_base (p : Int) (g : List Bool → Int) : ∀ a, DegZp p 0 (a + 1) g
  | a => degTp_eqd (Nat.zero_add a) (degTp_mono (degTp_ext (fun y hy => match y, hy with
      | [], _ => cm_refl p (g [])) (degTp_const p 0 (g []))) a)

/-- **The ω-split modulo p = 2h − 1.** -/
theorem splitW (h ω ω' u : Int) (hw : CongM (2 * h - 1) (ω * ω') 1) (hu : CongM (2 * h - 1) ((ω - 1) * u) 1) :
    ∀ (k a b : Nat), k + 1 ≤ a + b → ∀ g : List Bool → Int, ∃ A B : List Bool → Int,
      DegZp (2 * h - 1) k a A ∧ DegZp (2 * h - 1) k b B ∧
      ∀ x : List Bool, x.length = k → CongM (2 * h - 1) (A x + wL ω x * B x) (g x)
  | 0, 0, 0, hab, _ => absurd hab (Nat.not_succ_le_zero 0)
  | 0, a + 1, _, _, g => ⟨g, fun _ => 0, degZ_base _ g a, degZ_zero _ 0 _, fun x hx => match x, hx with
      | [], _ => cm_of_eq (by show g [] + 1 * 0 = g []; generalize g [] = v; lib_int)⟩
  | 0, 0, b + 1, _, g => ⟨fun _ => 0, g, degZ_zero _ 0 _, degZ_base _ g b, fun x hx => match x, hx with
      | [], _ => cm_of_eq (by show 0 + 1 * g [] = g []; generalize g [] = v; lib_int)⟩
  | k + 1, a, b, hab, g => by
    have hu' : k + 1 ≤ a + (b - 1) := by
      match b, hab with
      | 0, hab => exact Nat.le_trans (Nat.le_succ _) hab
      | b' + 1, hab => exact Nat.le_of_succ_le_succ (Nat.le_trans hab (Nat.le_of_eq (Nat.add_succ a b')))
    have hv' : k + 1 ≤ (a - 1) + b := by
      match a, hab with
      | 0, hab => exact Nat.le_trans (Nat.le_succ _) hab
      | a' + 1, hab => exact Nat.le_of_succ_le_succ (Nat.le_trans hab (Nat.le_of_eq (Nat.succ_add a' b)))
    obtain ⟨Au, Bu, hAu, hBu, cu⟩ := splitW h ω ω' u hw hu k a (b - 1) hu'
      (fun x => g (false :: x) - u * (g (true :: x) - g (false :: x)))
    obtain ⟨Av, Bv, hAv, hBv, cv⟩ := splitW h ω ω' u hw hu k (a - 1) b hv'
      (fun x => u * (g (true :: x) - g (false :: x)))
    refine ⟨fun y => Au y.tail + (1 + (ω - 1) * i3 (projB 0 y)) * Av y.tail,
      fun y => Bv y.tail + (1 + (ω' - 1) * i3 (projB 0 y)) * Bu y.tail,
      degZ_add a (degZ_lift a hAu) (degZ_lin h 1 (ω - 1) a hAv),
      degZ_add b (degZ_lift b hBv) (degZ_lin h 1 (ω' - 1) b hBu), ?_⟩
    intro y hy
    match y, hy with
    | c :: x, hy =>
      have hl : x.length = k := Nat.succ.inj hy
      have c1 : CongM (2 * h - 1) (Au x + wL ω x * Bu x) (g (false :: x) - u * (g (true :: x) - g (false :: x))) :=
        cu x hl
      have c2 : CongM (2 * h - 1) (Av x + wL ω x * Bv x) (u * (g (true :: x) - g (false :: x))) := cv x hl
      have hY : yW ω c = 1 + (ω - 1) * i3 c := by
        cases c
        · show (1 : Int) = 1 + (ω - 1) * 0; generalize ω = w; lib_int
        · show ω = 1 + (ω - 1) * 1; generalize ω = w; lib_int
      have c3 : CongM (2 * h - 1) ((1 + (ω - 1) * i3 c) * (1 + (ω' - 1) * i3 c) - 1) 0 := by
        cases c
        · exact cm_of_eq (by show (1 + (ω - 1) * 0) * (1 + (ω' - 1) * 0) - 1 = (0 : Int); generalize ω = w; generalize ω' = w'; lib_int)
        · refine cm_trans (cm_of_eq ?_) (cm_add hw (cm_refl _ (-1)))
          show (1 + (ω - 1) * 1) * (1 + (ω' - 1) * 1) - 1 = ω * ω' + -1
          generalize ω = w; generalize ω' = w'; lib_int
      have c4 : CongM (2 * h - 1) ((g (false :: x) - u * (g (true :: x) - g (false :: x))) +
          (1 + (ω - 1) * i3 c) * (u * (g (true :: x) - g (false :: x)))) (g (c :: x)) := by
        cases c
        · exact cm_of_eq (by
            show (g (false :: x) - u * (g (true :: x) - g (false :: x))) +
              (1 + (ω - 1) * 0) * (u * (g (true :: x) - g (false :: x))) = g (false :: x)
            generalize g (false :: x) = g0; generalize g (true :: x) = g1; generalize ω = w; generalize u = U; lib_int)
        · have m := cm_add (cm_refl (2 * h - 1) (g (false :: x))) (cm_mul hu (cm_refl (2 * h - 1) (g (true :: x) - g (false :: x))))
          refine cm_trans (cm_of_eq ?_) (cm_trans m (cm_of_eq ?_))
          · show (g (false :: x) - u * (g (true :: x) - g (false :: x))) +
              (1 + (ω - 1) * 1) * (u * (g (true :: x) - g (false :: x))) =
              g (false :: x) + (ω - 1) * u * (g (true :: x) - g (false :: x))
            generalize g (false :: x) = g0; generalize g (true :: x) = g1; generalize ω = w; generalize u = U; lib_int
          · show g (false :: x) + 1 * (g (true :: x) - g (false :: x)) = g (true :: x)
            generalize g (false :: x) = g0; generalize g (true :: x) = g1; lib_int
      show CongM (2 * h - 1) ((Au x + (1 + (ω - 1) * i3 c) * Av x) +
        (yW ω c * wL ω x) * (Bv x + (1 + (ω' - 1) * i3 c) * Bu x)) (g (c :: x))
      rw [hY]
      refine cm_trans ?_ c4
      generalize g (false :: x) - u * (g (true :: x) - g (false :: x)) = U at c1 ⊢
      generalize u * (g (true :: x) - g (false :: x)) = V at c2 ⊢
      generalize (1 + (ω - 1) * i3 c) = Y at c3 ⊢
      generalize (1 + (ω' - 1) * i3 c) = Y' at c3 ⊢
      generalize Au x = au at c1 ⊢; generalize Av x = av at c2 ⊢; generalize Bu x = bu at c1 ⊢
      generalize Bv x = bv at c2 ⊢; generalize wL ω x = w at c1 c2 ⊢
      have m := cm_add (cm_add c1 (cm_mul (cm_refl _ Y) c2)) (cm_mul c3 (cm_refl _ (w * bu)))
      refine cm_trans (cm_of_eq ?_) (cm_trans m (cm_of_eq ?_))
      · lib_int
      · lib_int

end LibAccSplitW

#print axioms LibAccSplitW.cm_of_eq
#print axioms LibAccSplitW.degZ_zero
#print axioms LibAccSplitW.degZ_ext
#print axioms LibAccSplitW.degZ_add
#print axioms LibAccSplitW.lift_tail
#print axioms LibAccSplitW.degZ_lift
#print axioms LibAccSplitW.lin0
#print axioms LibAccSplitW.cm_mul0
#print axioms LibAccSplitW.degZ_lin
#print axioms LibAccSplitW.degZ_base
#print axioms LibAccSplitW.splitW
