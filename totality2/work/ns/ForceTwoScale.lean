/-
  ns/ForceTwoScale.lean — T37 cycle 993 (goal G648, piece b2): the two-scale Galerkin force bound, over an ordered field.
  Split u at the cutoff |kz|_∞ = R into u_low + u_high (Nl is linear in u, |X+Y|² ≤ 2|X|² + 2|Y|²) and apply
  ForceSob.total_sob twice with cast weights (no square roots):
    low part:  μ = |k|_∞ on low modes, |k|_∞² on high modes   ⇒  H ≤ Z(u),  Σν² ≤ (2R+1)³ + 135/(R+1)
    high part: μ = T on low modes,      |k|_∞² on high modes   ⇒  H ≤ A(u),  Σν² ≤ (2R+1)³/T² + 135/(R+1)
  Result (two_scale):
    Σ_r |N_r(u,v)|² ≤ 2ι²·[Z(u)·C₁·Z(v) + A(u)·C₂·Z(v)],
    C₁ = (2R+1)³ + 135/(R+1),  C₂ = (2R+1)³/T² + 135/(R+1),
  with Z(u) = Σ|k|²|u|², A(u) = Σ|k|⁴|u|², uniformly in the truncation. With T large and R ~ Z/ν² the A-term is
  absorbed by the dissipation (next piece).

  Lean 4 core plus ns/WeightSplit, ns/ForceBilin (Nl_add_left), ns/ForceLip (Nl_congr), ns/NormCompare, ns/EnstGalerkin.
-/
import ns.WeightSplit
import ns.ForceBilin
import ns.ForceLip
import ns.NormCompare
import ns.EnstGalerkin

namespace ForceTwoScale
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ForceSob
  AbelCount LatticeStep LatticeSum ModeCount CubeCount LatticeBound ForceUniform NormCompare WeightSplit
  EnstGalerkin ForceBilin GoodModesQ

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

def z3 : V3 R := ⟨K.zero, K.zero, K.zero⟩

def uLo (Rc : Nat) (kz : I → Mode) (u : I → V3 R) (p : I) : V3 R := cond (lowB Rc kz p) (u p) (z3 K)
def uHi (Rc : Nat) (kz : I → Mode) (u : I → V3 R) (p : I) : V3 R := cond (lowB Rc kz p) (z3 K) (u p)

theorem split_u (Rc : Nat) (kz : I → Mode) (u : I → V3 R) (p : I) :
    u p = addF K (uLo K Rc kz u) (uHi K Rc kz u) p := by
  show u p = add3 K (cond (lowB Rc kz p) (u p) (z3 K)) (cond (lowB Rc kz p) (z3 K) (u p))
  cases lowB Rc kz p with
  | true =>
    apply ForceBilin.v3_ext
    · show (u p).x = K.add (u p).x K.zero; lib_ring
    · show (u p).y = K.add (u p).y K.zero; lib_ring
    · show (u p).z = K.add (u p).z K.zero; lib_ring
  | false =>
    apply ForceBilin.v3_ext
    · show (u p).x = K.add K.zero (u p).x; lib_ring
    · show (u p).y = K.add K.zero (u p).y; lib_ring
    · show (u p).z = K.add K.zero (u p).z; lib_ring

theorem sq2 (X Y : V3 R) :
    Le K O.toCone (dot3 K (add3 K X Y) (add3 K X Y))
      (K.add (K.mul (K.add K.one K.one) (dot3 K X X)) (K.mul (K.add K.one K.one) (dot3 K Y Y))) :=
  ⟨dot3 K (add3 K X (neg3 K Y)) (add3 K X (neg3 K Y)), dot3_nn K O.toCone _, by
    show K.add (K.add (K.add (K.mul (K.add X.x Y.x) (K.add X.x Y.x)) (K.mul (K.add X.y Y.y) (K.add X.y Y.y)))
        (K.mul (K.add X.z Y.z) (K.add X.z Y.z)))
      (K.add (K.add (K.mul (K.add X.x (K.neg Y.x)) (K.add X.x (K.neg Y.x))) (K.mul (K.add X.y (K.neg Y.y)) (K.add X.y (K.neg Y.y))))
        (K.mul (K.add X.z (K.neg Y.z)) (K.add X.z (K.neg Y.z))))
      = K.add (K.mul (K.add K.one K.one) (K.add (K.add (K.mul X.x X.x) (K.mul X.y X.y)) (K.mul X.z X.z)))
        (K.mul (K.add K.one K.one) (K.add (K.add (K.mul Y.x Y.x) (K.mul Y.y Y.y)) (K.mul Y.z Y.z)))
    lib_ring⟩

def nn (kz : I → Mode) (p : I) : R := castN K (nrm (kz p))
def ivn (kz : I → Mode) (p : I) : R := inv (castN K (nrm (kz p)))

def mu1 (Rc : Nat) (kz : I → Mode) (p : I) : R :=
  cond (lowB Rc kz p) (nn K kz p) (K.mul (nn K kz p) (nn K kz p))
def nu1 (Rc : Nat) (kz : I → Mode) (p : I) : R :=
  cond (lowB Rc kz p) (ivn K inv kz p) (K.mul (ivn K inv kz p) (ivn K inv kz p))
def mu2 (Rc t : Nat) (kz : I → Mode) (p : I) : R :=
  cond (lowB Rc kz p) (castN K (t + 1)) (K.mul (nn K kz p) (nn K kz p))
def nu2 (Rc t : Nat) (kz : I → Mode) (p : I) : R :=
  cond (lowB Rc kz p) (inv (castN K (t + 1))) (K.mul (ivn K inv kz p) (ivn K inv kz p))

include O mul_inv h10 in
theorem nn_ivn (kz : I → Mode) (h1 : ∀ p, 1 ≤ nrm (kz p)) (p : I) : K.mul (nn K kz p) (ivn K inv kz p) = K.one :=
  inv_cast K O inv mul_inv h10 _ (h1 p)

include O mul_inv h10 in
theorem munu1 (Rc : Nat) (kz : I → Mode) (h1 : ∀ p, 1 ≤ nrm (kz p)) (p : I) :
    K.mul (mu1 K Rc kz p) (nu1 K inv Rc kz p) = K.one := by
  have e := nn_ivn K O inv mul_inv h10 kz h1 p
  show K.mul (cond (lowB Rc kz p) _ _) (cond (lowB Rc kz p) _ _) = K.one
  cases lowB Rc kz p with
  | true => exact e
  | false =>
    show K.mul (K.mul (nn K kz p) (nn K kz p)) (K.mul (ivn K inv kz p) (ivn K inv kz p)) = K.one
    calc _ = K.mul (K.mul (nn K kz p) (ivn K inv kz p)) (K.mul (nn K kz p) (ivn K inv kz p)) := by lib_ring
      _ = K.one := by rw [e]; lib_ring

include O mul_inv h10 in
theorem munu2 (Rc t : Nat) (kz : I → Mode) (h1 : ∀ p, 1 ≤ nrm (kz p)) (p : I) :
    K.mul (mu2 K Rc t kz p) (nu2 K inv Rc t kz p) = K.one := by
  have e := nn_ivn K O inv mul_inv h10 kz h1 p
  show K.mul (cond (lowB Rc kz p) _ _) (cond (lowB Rc kz p) _ _) = K.one
  cases lowB Rc kz p with
  | true => exact mul_inv _ (cast_succ_ne K O h10 t)
  | false =>
    show K.mul (K.mul (nn K kz p) (nn K kz p)) (K.mul (ivn K inv kz p) (ivn K inv kz p)) = K.one
    calc _ = K.mul (K.mul (nn K kz p) (ivn K inv kz p)) (K.mul (nn K kz p) (ivn K inv kz p)) := by lib_ring
      _ = K.one := by rw [e]; lib_ring

include O mul_inv h10 in
theorem ivn_le (kz : I → Mode) (h1 : ∀ p, 1 ≤ nrm (kz p)) (p : I) :
    O.nn (ivn K inv kz p) ∧ Le K O.toCone (K.mul (ivn K inv kz p) (ivn K inv kz p)) K.one := by
  have e := nn_ivn K O inv mul_inv h10 kz h1 p
  have hn : O.nn (nn K kz p) := RatModel.nn_cast K O.toCone _
  have hi : O.nn (ivn K inv kz p) := BaselQ.inv_nn K O inv _ hn e
  refine ⟨hi, ?_⟩
  -- ivn ≤ 1: 1 = n·ivn = ivn + (n − 1)·ivn
  have hle : Le K O.toCone (ivn K inv kz p) K.one := by
    cases hm : nrm (kz p) with
    | zero =>
      have h1p := h1 p
      rw [hm] at h1p
      exact absurd h1p (Nat.not_succ_le_zero 0)
    | succ m =>
      have e' : K.mul (castN K (m + 1)) (ivn K inv kz p) = K.one := by
        have : nn K kz p = castN K (m + 1) := by show castN K (nrm (kz p)) = _; rw [hm]
        rw [← this]; exact e
      refine ⟨K.mul (castN K m) (ivn K inv kz p), O.nn_mul _ _ (RatModel.nn_cast K O.toCone m) hi, ?_⟩
      rw [← e']; show _ = K.mul (K.add K.one (castN K m)) _; lib_ring
  have h2 := le_mul_nn K O.toCone (ivn K inv kz p) _ _ hi hle
  have e1 : K.mul (ivn K inv kz p) K.one = ivn K inv kz p := by lib_ring
  rw [e1] at h2
  exact le_trans' K O.toCone _ _ _ h2 hle

theorem H1p (Rc : Nat) (kz : I → Mode) (u : I → V3 R) (p : I) :
    Le K O.toCone (K.mul (K.mul (mu1 K Rc kz p) (mu1 K Rc kz p)) (dot3 K (uLo K Rc kz u p) (uLo K Rc kz u p)))
      (K.mul (wt K kz p) (dot3 K (u p) (u p))) := by
  have hw : O.nn (K.mul (wt K kz p) (dot3 K (u p) (u p))) := O.nn_mul _ _ (dot3_nn K O.toCone _) (dot3_nn K O.toCone _)
  show Le K O.toCone (K.mul (K.mul (cond (lowB Rc kz p) _ _) (cond (lowB Rc kz p) _ _))
    (dot3 K (cond (lowB Rc kz p) (u p) (z3 K)) (cond (lowB Rc kz p) (u p) (z3 K)))) _
  cases lowB Rc kz p with
  | true => exact le_mul_right' K O.toCone (nrm_le_dot K O.toCone (kz p)) (dot3_nn K O.toCone _)
  | false =>
    refine ⟨K.mul (wt K kz p) (dot3 K (u p) (u p)), hw, ?_⟩
    show K.add (K.mul (K.mul (K.mul (nn K kz p) (nn K kz p)) (K.mul (nn K kz p) (nn K kz p)))
      (K.add (K.add (K.mul K.zero K.zero) (K.mul K.zero K.zero)) (K.mul K.zero K.zero))) _ = _
    lib_ring

theorem H2p (Rc t : Nat) (kz : I → Mode) (u : I → V3 R) (p : I) :
    Le K O.toCone (K.mul (K.mul (mu2 K Rc t kz p) (mu2 K Rc t kz p)) (dot3 K (uHi K Rc kz u p) (uHi K Rc kz u p)))
      (K.mul (K.mul (wt K kz p) (wt K kz p)) (dot3 K (u p) (u p))) := by
  have hw : O.nn (K.mul (K.mul (wt K kz p) (wt K kz p)) (dot3 K (u p) (u p))) :=
    O.nn_mul _ _ (O.nn_sq _) (dot3_nn K O.toCone _)
  show Le K O.toCone (K.mul (K.mul (cond (lowB Rc kz p) _ _) (cond (lowB Rc kz p) _ _))
    (dot3 K (cond (lowB Rc kz p) (z3 K) (u p)) (cond (lowB Rc kz p) (z3 K) (u p)))) _
  cases lowB Rc kz p with
  | true =>
    refine ⟨K.mul (K.mul (wt K kz p) (wt K kz p)) (dot3 K (u p) (u p)), hw, ?_⟩
    show K.add (K.mul (K.mul (castN K (t + 1)) (castN K (t + 1)))
      (K.add (K.add (K.mul K.zero K.zero) (K.mul K.zero K.zero)) (K.mul K.zero K.zero))) _ = _
    lib_ring
  | false => exact le_mul_right' K O.toCone (nrm4_le K O.toCone (kz p)) (dot3_nn K O.toCone _)

include O mul_inv h10 in
theorem S1p (Rc : Nat) (kz : I → Mode) (h1 : ∀ p, 1 ≤ nrm (kz p)) (p : I) :
    Le K O.toCone (K.mul (nu1 K inv Rc kz p) (nu1 K inv Rc kz p)) (cond (lowB Rc kz p) K.one (f4 K inv (nrm (kz p)))) := by
  have hb := (ivn_le K O inv mul_inv h10 kz h1 p).2
  show Le K O.toCone (K.mul (cond (lowB Rc kz p) _ _) (cond (lowB Rc kz p) _ _)) (cond (lowB Rc kz p) _ _)
  cases lowB Rc kz p with
  | true => exact hb
  | false => exact le_refl' K O.toCone _

theorem S2p (Rc t : Nat) (kz : I → Mode) (p : I) :
    Le K O.toCone (K.mul (nu2 K inv Rc t kz p) (nu2 K inv Rc t kz p))
      (cond (lowB Rc kz p) (K.mul (inv (castN K (t + 1))) (inv (castN K (t + 1)))) (f4 K inv (nrm (kz p)))) := by
  show Le K O.toCone (K.mul (cond (lowB Rc kz p) _ _) (cond (lowB Rc kz p) _ _)) (cond (lowB Rc kz p) _ _)
  cases lowB Rc kz p with
  | true => exact le_refl' K O.toCone _
  | false => exact le_refl' K O.toCone _

def cube (Rc : Nat) : Nat := (2 * Rc + 1) * ((2 * Rc + 1) * (2 * Rc + 1))

/-- monotone product step: x ≤ x', y ≤ y', x ≥ 0, c ≥ 0 ⇒ c·(x·(y·z)) ≤ c·(x'·(y'·z)) for z ≥ 0 -/
theorem mono3 (c x x' y y' z : R) (hc : O.nn c) (hx : O.nn x) (hz : O.nn z) (hy'z : O.nn (K.mul y' z))
    (h1 : Le K O.toCone x x') (h2 : Le K O.toCone y y') :
    Le K O.toCone (K.mul c (K.mul x (K.mul y z))) (K.mul c (K.mul x' (K.mul y' z))) := by
  have a := le_mul_right' K O.toCone h2 hz
  have b := le_mul_nn K O.toCone x _ _ hx a
  have d := le_mul_right' K O.toCone h1 hy'z
  exact le_mul_nn K O.toCone c _ _ hc (le_trans' K O.toCone _ _ _ b d)

include mul_inv h10 in
theorem two_scale (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (M : Nat) (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1) (Rc t : Nat) (hRM : Rc ≤ M)
    (ι : R) (u v : I → V3 R) :
    Le K O.toCone (lsum K (fun r => dot3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) u v r)
        (Nl K l (TriadSparse.delta K kz) ι (kv K kz) u v r)) l)
      (K.add
        (K.mul (K.add K.one K.one) (K.mul (K.mul ι ι) (K.mul (lsum K (fun p => K.mul (wt K kz p) (dot3 K (u p) (u p))) l)
          (K.mul (K.add (K.mul (castN K (cube Rc)) K.one) (K.mul (castN K 135) (iv K inv (Rc + 1))))
            (lsum K (fun q => K.mul (wt K kz q) (dot3 K (v q) (v q))) l)))))
        (K.mul (K.add K.one K.one) (K.mul (K.mul ι ι) (K.mul (lsum K (fun p => K.mul (K.mul (wt K kz p) (wt K kz p)) (dot3 K (u p) (u p))) l)
          (K.mul (K.add (K.mul (castN K (cube Rc)) (K.mul (inv (castN K (t + 1))) (inv (castN K (t + 1)))))
              (K.mul (castN K 135) (iv K inv (Rc + 1))))
            (lsum K (fun q => K.mul (wt K kz q) (dot3 K (v q) (v q))) l)))))) := by
  have hsplit : ∀ r, Nl K l (TriadSparse.delta K kz) ι (kv K kz) u v r
      = add3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (uLo K Rc kz u) v r)
          (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (uHi K Rc kz u) v r) := by
    intro r
    rw [ForceLip.Nl_congr K l _ ι _ u (addF K (uLo K Rc kz u) (uHi K Rc kz u)) v v r (split_u K Rc kz u) (fun _ => rfl),
      Nl_add_left]
  rw [lsum_ext K _ _ (fun r => by rw [hsplit r]) l]
  have s1 := lsum_le K O.toCone _ _ (fun r => sq2 K O
    (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (uLo K Rc kz u) v r)
    (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (uHi K Rc kz u) v r)) l
  rw [lsum_add, lsum_mul_left, lsum_mul_left] at s1
  refine le_trans' K O.toCone _ _ _ s1 (le_add' K O.toCone _ _ _ _ ?_ ?_)
  · have T := total_sob K O.toCone l (TriadSparse.delta K kz) ι (kv K kz) (uLo K Rc kz u) v (mu1 K Rc kz) (nu1 K inv Rc kz)
      (delta01 K kz) (munu1 K O inv mul_inv h10 Rc kz h1)
      (fun p r => TriadSparse.spA K O.toCone kz l hd p r) (fun p q => TriadSparse.spB K O.toCone kz l hd p q)
    have hH := lsum_le K O.toCone _ _ (fun p => H1p K O Rc kz u p) l
    have hS := le_trans' K O.toCone _ _ _ (lsum_le K O.toCone _ _ (fun p => S1p K O inv mul_inv h10 Rc kz h1 p) l)
      (s_split K O inv mul_inv h10 Rc l kz hd M hM hRM K.one (RatModel.nn_one' K O.toCone))
    have nH : O.nn (lsum K (fun p => K.mul (K.mul (mu1 K Rc kz p) (mu1 K Rc kz p)) (dot3 K (uLo K Rc kz u p) (uLo K Rc kz u p))) l) :=
      lsum_nn K O.toCone _ (fun p => O.nn_mul _ _ (O.nn_sq _) (dot3_nn K O.toCone _)) l
    have nZu : O.nn (lsum K (fun p => K.mul (wt K kz p) (dot3 K (u p) (u p))) l) :=
      lsum_nn K O.toCone _ (fun p => O.nn_mul _ _ (dot3_nn K O.toCone _) (dot3_nn K O.toCone _)) l
    have nZv : O.nn (lsum K (fun q => K.mul (wt K kz q) (dot3 K (v q) (v q))) l) :=
      lsum_nn K O.toCone _ (fun q => O.nn_mul _ _ (dot3_nn K O.toCone _) (dot3_nn K O.toCone _)) l
    have nC : O.nn (K.add (K.mul (castN K (cube Rc)) K.one) (K.mul (castN K 135) (iv K inv (Rc + 1)))) :=
      O.nn_add _ _ (O.nn_mul _ _ (RatModel.nn_cast K O.toCone _) (RatModel.nn_one' K O.toCone))
        (O.nn_mul _ _ (RatModel.nn_cast K O.toCone _) (iv_nn K O inv mul_inv h10 Rc))
    have m := mono3 K O (K.mul ι ι) _ _ _ _ _ (O.nn_sq ι) nH nZv (O.nn_mul _ _ nC nZv) hH hS
    exact le_mul_nn K O.toCone _ _ _ (O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone))
      (le_trans' K O.toCone _ _ _ T m)
  · have T := total_sob K O.toCone l (TriadSparse.delta K kz) ι (kv K kz) (uHi K Rc kz u) v (mu2 K Rc t kz) (nu2 K inv Rc t kz)
      (delta01 K kz) (munu2 K O inv mul_inv h10 Rc t kz h1)
      (fun p r => TriadSparse.spA K O.toCone kz l hd p r) (fun p q => TriadSparse.spB K O.toCone kz l hd p q)
    have hH := lsum_le K O.toCone _ _ (fun p => H2p K O Rc t kz u p) l
    have hS := le_trans' K O.toCone _ _ _ (lsum_le K O.toCone _ _ (fun p => S2p K O inv Rc t kz p) l)
      (s_split K O inv mul_inv h10 Rc l kz hd M hM hRM _ (O.nn_sq _))
    have nH : O.nn (lsum K (fun p => K.mul (K.mul (mu2 K Rc t kz p) (mu2 K Rc t kz p)) (dot3 K (uHi K Rc kz u p) (uHi K Rc kz u p))) l) :=
      lsum_nn K O.toCone _ (fun p => O.nn_mul _ _ (O.nn_sq _) (dot3_nn K O.toCone _)) l
    have nAu : O.nn (lsum K (fun p => K.mul (K.mul (wt K kz p) (wt K kz p)) (dot3 K (u p) (u p))) l) :=
      lsum_nn K O.toCone _ (fun p => O.nn_mul _ _ (O.nn_sq _) (dot3_nn K O.toCone _)) l
    have nZv : O.nn (lsum K (fun q => K.mul (wt K kz q) (dot3 K (v q) (v q))) l) :=
      lsum_nn K O.toCone _ (fun q => O.nn_mul _ _ (dot3_nn K O.toCone _) (dot3_nn K O.toCone _)) l
    have nC : O.nn (K.add (K.mul (castN K (cube Rc)) (K.mul (inv (castN K (t + 1))) (inv (castN K (t + 1)))))
        (K.mul (castN K 135) (iv K inv (Rc + 1)))) :=
      O.nn_add _ _ (O.nn_mul _ _ (RatModel.nn_cast K O.toCone _) (O.nn_sq _))
        (O.nn_mul _ _ (RatModel.nn_cast K O.toCone _) (iv_nn K O inv mul_inv h10 Rc))
    have m := mono3 K O (K.mul ι ι) _ _ _ _ _ (O.nn_sq ι) nH nZv (O.nn_mul _ _ nC nZv) hH hS
    exact le_mul_nn K O.toCone _ _ _ (O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone))
      (le_trans' K O.toCone _ _ _ T m)

end Gen

end ForceTwoScale

#print axioms ForceTwoScale.split_u
#print axioms ForceTwoScale.sq2
#print axioms ForceTwoScale.munu1
#print axioms ForceTwoScale.munu2
#print axioms ForceTwoScale.ivn_le
#print axioms ForceTwoScale.H1p
#print axioms ForceTwoScale.H2p
#print axioms ForceTwoScale.S1p
#print axioms ForceTwoScale.S2p
#print axioms ForceTwoScale.two_scale
