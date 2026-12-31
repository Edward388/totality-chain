/-
  T330 piece 3519. found/Pnp3519 -- cell 5 (S5-c): the S5 chain closes given the power lower bound.
  The formula size cA4 and modulus condition modP4 of Pnp3490 are the same as window 4's LibAccFmSize.cA and
  LibAccFmCirc.modP (cA_eq, mp_A), and the reachability function of Pnp3492 is window 4's LibAccW5Reach.rch
  (orN_eq, rch_eq). So the polynomial-size formulas that forms_poly (Pnp3505) builds from W5L in InAccD are exactly
  the input of window 4's no_forms (LibAccW5Poly), and W5L is not in InAccD whenever the power lower bound PowLB holds
  for every M (w5_not_inAccD). PowLB stays a hypothesis of the theorem, not an axiom.
    * cA_eq, cL_eq, mp_A, mp_L, orN_eq, rch_eq, w5_not_inAccD.
  CIC dependence: none.
-/
import found.Pnp3505
import lib.acc.AccW5Poly
namespace Found.Pnp3519
set_option autoImplicit false
open Found.Pnp815 (AF AFL evA dpA)
open Found.Pnp3490 (cA4 cL4 modP4 modPL4)
open Found.Pnp3493 (W5L)

mutual
theorem cA_eq : forall f : AF, cA4 f = LibAccFmSize.cA f
  | .var _ => rfl
  | .neg f => congrArg (fun t => t + 1) (cA_eq f)
  | .andG l => congrArg (fun t => t + 1) (cL_eq l)
  | .orG l => congrArg (fun t => t + 1) (cL_eq l)
  | .modG _ l => congrArg (fun t => t + 1) (cL_eq l)
theorem cL_eq : forall l : AFL, cL4 l = LibAccFmSize.cL l
  | .nil => rfl
  | .cons f l => by
    show cA4 f + cL4 l + 1 = LibAccFmSize.cA f + LibAccFmSize.cL l + 1
    rw [cA_eq f, cL_eq l]
end

mutual
theorem mp_A (P : Nat -> Prop) : forall f : AF, modP4 P f -> LibAccFmCirc.modP P f
  | .var _, _ => True.intro
  | .neg f, h => mp_A P f h
  | .andG l, h => mp_L P l h
  | .orG l, h => mp_L P l h
  | .modG _ l, h => ⟨h.1, mp_L P l h.2⟩
theorem mp_L (P : Nat -> Prop) : forall l : AFL, modPL4 P l -> LibAccFmCirc.modPL P l
  | .nil, _ => True.intro
  | .cons f l, h => ⟨mp_A P f h.1, mp_L P l h.2⟩
end

theorem orN_eq (f g : Nat -> Bool) (h : forall c, f c = g c) :
    forall n, Found.Pnp3492.orN f n = LibAccW5Reach.orN g n
  | 0 => rfl
  | n + 1 => by
    show (Found.Pnp3492.orN f n || f n) = (LibAccW5Reach.orN g n || g n)
    rw [orN_eq f g h n, h n]

theorem rch_eq (x : Nat -> Bool) : forall n a b, Found.Pnp3492.rch x n a b = LibAccW5Reach.rch x n a b
  | 0, _, _ => rfl
  | n + 1, a, b =>
    orN_eq (fun c => Found.Pnp3492.rch x n a c && Found.Pnp3492.ed x n c b)
      (fun c => LibAccW5Reach.rch x n a c && LibAccW5Reach.ed x n c b)
      (fun c => by
        show (Found.Pnp3492.rch x n a c && x (25 * n + 5 * c + b)) = (LibAccW5Reach.rch x n a c && x (25 * n + 5 * c + b))
        rw [rch_eq x n a c]) 5

/-- **S5: W5L is not in InAccD, given the power lower bound PowLB for every modulus bound M.** -/
theorem w5_not_inAccD
    (hL : forall M, LibAccAmpW5.PowLB (LibAccW5SplitG.CompG (LibAccW5SplitG.AccG (LibAccFmSize.fac M))) 1 0 0) :
    Not (Found.Pnp2329.InAccD W5L) := fun hW =>
  match Found.Pnp3505.forms_poly hW with
  | ⟨M, C0, k0, dd, hk, hF⟩ =>
    LibAccW5Poly.no_forms M (hL M) C0 k0 dd hk (fun n hn =>
      match hF n hn with
      | ⟨F, hFk, hev⟩ =>
        ⟨F, fun k hk' =>
          match hFk k hk' with
          | ⟨a, b, c⟩ => ⟨(cA_eq (F k)) ▸ a, b, mp_A _ (F k) c⟩,
         fun c d hc hd x => (hev c d hc hd x).trans (rch_eq x n c d)⟩)

end Found.Pnp3519

#print axioms Found.Pnp3519.cA_eq
#print axioms Found.Pnp3519.cL_eq
#print axioms Found.Pnp3519.mp_A
#print axioms Found.Pnp3519.mp_L
#print axioms Found.Pnp3519.orN_eq
#print axioms Found.Pnp3519.rch_eq
#print axioms Found.Pnp3519.w5_not_inAccD
