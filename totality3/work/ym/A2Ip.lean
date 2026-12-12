/-
  ym/A2Ip — T45, G53 (A) at n = 2, step 1: general shift lemma and the inner products used by the n = 2 identity.
    Rgen   ⟨x(·+a), x(·+a+k)⟩ = R_k − Σ_{i<a} x_i x_{i+k}   (x vanishing from L on)
  Lean 4 core only, no axioms.
-/
import ym.A1C

namespace A2Ip

open YMChain QBinom CgWindow A1Ip

variable {R : Type} (K : DetChain.CRing R)

section g

variable (x : Nat → R) (L : Nat) (hz : ∀ t, L ≤ t → x t = K.zero)

/-- boundary sum Σ_{i<a} x_i x_{i+k} -/
def Bs (k a : Nat) : R := sumN K (fun i => K.mul (x i) (x (i + k))) a

include hz in
theorem Rgen (k : Nat) : ∀ a m, ip K (fun i => x (i + a)) (fun i => x (i + a + k)) (L + m)
    = K.add (Rk K x L k) (K.neg (Bs K x k a))
  | 0, m => by
    rw [show (fun i => x (i + 0)) = x from rfl]
    show ip K x (fun i => x (i + 0 + k)) (L + m) = _
    rw [ip_ext K x x (fun i => x (i + 0 + k)) (fun i => x (i + k)) (fun _ => rfl) (fun i => by rw [Nat.add_zero]),
      Rtail K x L hz]
    show _ = K.add (Rk K x L k) (K.neg K.zero); lib_ring
  | a + 1, m => by
    have h := Rgen k a (m + 1)
    rw [show L + (m + 1) = L + m + 1 from rfl, ip_head] at h
    have h' : ip K (fun i => x (i + (a + 1))) (fun i => x (i + (a + 1) + k)) (L + m)
        = ip K (fun i => x (i + 1 + a)) (fun i => x (i + 1 + a + k)) (L + m) :=
      ip_ext K _ _ _ _ (fun i => by rw [show i + (a + 1) = i + 1 + a by lib_nat]) (fun i => by rw [show i + (a + 1) + k = i + 1 + a + k by lib_nat]) _
    rw [h']
    have e : K.add (K.mul (x (0 + a)) (x (0 + a + k))) (ip K (fun i => x (i + 1 + a)) (fun i => x (i + 1 + a + k)) (L + m))
        = K.add (Rk K x L k) (K.neg (Bs K x k a)) := h
    rw [Nat.zero_add] at e
    show _ = K.add (Rk K x L k) (K.neg (K.add (Bs K x k a) (K.mul (x a) (x (a + k)))))
    rw [show ip K (fun i => x (i + 1 + a)) (fun i => x (i + 1 + a + k)) (L + m)
        = K.add (K.add (Rk K x L k) (K.neg (Bs K x k a))) (K.neg (K.mul (x a) (x (a + k)))) by rw [← e]; lib_ring]
    lib_ring

/-- vanishing beyond the support -/
def Van (f : Nat → R) (c : Nat) : Prop := ∀ i, c ≤ i → f i = K.zero

include hz in
theorem van_x : Van K x L := hz

theorem van_zs (f : Nat → R) (c : Nat) (h : Van K f c) : Van K (Zs K f) (c + 1) := fun i hi => by
  cases i with
  | zero => exact absurd hi (Nat.not_succ_le_zero _)
  | succ i => exact h i (Nat.le_of_succ_le_succ hi)

include hz in
theorem van_c1 : Van K (c1v K x) (L + 1) := fun i hi => by
  unfold c1v
  rw [van_zs K x L hz i hi, hz (i + 1) (Nat.le_trans (Nat.le_succ L) (Nat.succ_le_succ (Nat.le_of_succ_le hi)))]
  lib_ring

include hz in
theorem van_p2 : Van K (p2v K x) (L + 2) := fun i hi => by
  cases i with
  | zero => exact absurd hi (Nat.not_succ_le_zero _)
  | succ i =>
    have hi' : L + 1 ≤ i := Nat.le_of_succ_le_succ hi
    show K.add (K.add (Zs K x i) (x (i + 1))) (x (i + 3)) = K.zero
    rw [van_zs K x L hz i hi', hz (i + 1) (Nat.le_trans (Nat.le_succ L) (Nat.le_trans hi' (Nat.le_succ i))),
      hz (i + 3) (Nat.le_trans (Nat.le_succ L) (Nat.le_trans hi' (LibNatLe.le_of_eq_add rfl)))]
    lib_ring

/-- range change: if the product vanishes from L+a on, the sums over L+a and L+a+d agree -/
theorem ip_range (u v : Nat → R) (a d : Nat) (h : ∀ i, L + a ≤ i → K.mul (u i) (v i) = K.zero) :
    ip K u v (L + a + d) = ip K u v (L + a) := ip_tail K u v (L + a) h d

theorem mul_van_l (u v : Nat → R) (c : Nat) (h : Van K u c) : ∀ i, c ≤ i → K.mul (u i) (v i) = K.zero := fun i hi => by
  rw [h i hi]; lib_ring

theorem mul_van_r (u v : Nat → R) (c : Nat) (h : Van K v c) : ∀ i, c ≤ i → K.mul (u i) (v i) = K.zero := fun i hi => by
  rw [h i hi]; lib_ring

include hz in
theorem Rg (k a m : Nat) (f g : Nat → R) (hf : ∀ i, f i = x (i + a)) (hg : ∀ i, g i = x (i + a + k)) :
    ip K f g (L + m) = K.add (Rk K x L k) (K.neg (Bs K x k a)) := by
  rw [ip_ext K f (fun i => x (i + a)) g (fun i => x (i + a + k)) hf hg]; exact Rgen K x L hz k a m

include hz in
theorem Rt (k m : Nat) (g : Nat → R) (hg : ∀ i, g i = x (i + k)) : ip K x g (L + m) = Rk K x L k := by
  rw [ip_ext K x x g (fun i => x (i + k)) (fun _ => rfl) hg]; exact Rtail K x L hz k m

include hz in
theorem f1 : ip K (Zs K (Zs K (Zs K x))) x (L + 6) = Rk K x L 3 := by
  show ip K _ _ (L + 5 + 1) = _; rw [ip_z1]; show ip K _ _ (L + 4 + 1) = _; rw [ip_z1]
  show ip K _ _ (L + 3 + 1) = _; rw [ip_z1]; exact Rt K x L hz 3 3 _ (fun i => rfl)

include hz in
theorem f2 : ip K (Zs K (Zs K x)) (fun i => x (i + 1)) (L + 6) = Rk K x L 3 := by
  show ip K _ _ (L + 5 + 1) = _; rw [ip_z1]; show ip K _ _ (L + 4 + 1) = _; rw [ip_z1]; exact Rt K x L hz 3 4 _ (fun i => rfl)

include hz in
theorem f3 : ip K (Zs K (Zs K (Zs K x))) (fun i => x (i + 1)) (L + 6) = Rk K x L 4 := by
  show ip K _ _ (L + 5 + 1) = _; rw [ip_z1]; show ip K _ _ (L + 4 + 1) = _; rw [ip_z1]
  show ip K _ _ (L + 3 + 1) = _; rw [ip_z1]; exact Rt K x L hz 4 3 _ (fun i => rfl)

include hz in
theorem f4 : ip K (Zs K (Zs K x)) x (L + 6) = Rk K x L 2 := by
  show ip K _ _ (L + 5 + 1) = _; rw [ip_z1]; show ip K _ _ (L + 4 + 1) = _; rw [ip_z1]; exact Rt K x L hz 2 4 _ (fun i => rfl)

include hz in
theorem f5 : ip K (Zs K (c1v K x)) (fun i => x (i + 1)) (L + 6)
    = K.add (Rk K x L 3) (K.add (Rk K x L 1) (K.neg (Bs K x 1 1))) := by
  show ip K _ _ (L + 5 + 1) = _; rw [ip_z1]; unfold c1v; rw [ip_add_l]
  have a : ip K (Zs K x) (fun i => x (i + 1 + 1)) (L + 5) = Rk K x L 3 := by
    show ip K _ _ (L + 4 + 1) = _; rw [ip_z1]; exact Rt K x L hz 3 4 _ (fun i => rfl)
  rw [a, Rg K x L hz 1 1 5 _ _ (fun i => rfl) (fun i => rfl)]

include hz in
theorem f6 : ip K (Zs K (c1v K x)) x (L + 6)
    = K.add (Rk K x L 2) (K.add (Rk K x L 0) (K.neg (Bs K x 0 1))) := by
  show ip K _ _ (L + 5 + 1) = _; rw [ip_z1]; unfold c1v; rw [ip_add_l]
  have a : ip K (Zs K x) (fun i => x (i + 1)) (L + 5) = Rk K x L 2 := by
    show ip K _ _ (L + 4 + 1) = _; rw [ip_z1]; exact Rt K x L hz 2 4 _ (fun i => rfl)
  rw [a, Rg K x L hz 0 1 5 _ _ (fun i => rfl) (fun i => rfl)]

include hz in
theorem f7 : ip K (p2v K x) (fun i => x (i + 1)) (L + 6)
    = K.add (K.mul (x 2) (x 1)) (K.add (Rk K x L 3) (K.add (K.add (Rk K x L 1) (K.neg (Bs K x 1 1))) (K.add (Rk K x L 1) (K.neg (Bs K x 1 2))))) := by
  show ip K _ _ (L + 5 + 1) = _; rw [ip_head]
  rw [ip_ext K (fun i => p2v K x (i + 1)) (fun i => K.add (K.add (Zs K x i) (x (i + 1))) (x (i + 3))) (fun i => x (i + 1 + 1)) (fun i => x (i + 2))
    (fun i => rfl) (fun i => rfl), ip_add_l, ip_add_l]
  have a : ip K (Zs K x) (fun i => x (i + 2)) (L + 5) = Rk K x L 3 := by
    show ip K _ _ (L + 4 + 1) = _; rw [ip_z1]; exact Rt K x L hz 3 4 _ (fun i => rfl)
  have b := Rg K x L hz 1 1 5 (fun i => x (i + 1)) (fun i => x (i + 2)) (fun i => rfl) (fun i => rfl)
  have c : ip K (fun i => x (i + 3)) (fun i => x (i + 2)) (L + 5) = K.add (Rk K x L 1) (K.neg (Bs K x 1 2)) := by
    rw [ip_comm]; exact Rg K x L hz 1 2 5 _ _ (fun i => rfl) (fun i => rfl)
  rw [a, b, c]; show K.add (K.mul (x 2) (x 1)) _ = _; lib_ring

include hz in
theorem f8 : ip K (p2v K x) x (L + 6)
    = K.add (K.mul (x 2) (x 0)) (K.add (Rk K x L 2) (K.add (K.add (Rk K x L 0) (K.neg (Bs K x 0 1))) (K.add (Rk K x L 2) (K.neg (Bs K x 2 1))))) := by
  show ip K _ _ (L + 5 + 1) = _; rw [ip_head]
  rw [ip_ext K (fun i => p2v K x (i + 1)) (fun i => K.add (K.add (Zs K x i) (x (i + 1))) (x (i + 3))) (fun i => x (i + 1)) (fun i => x (i + 1))
    (fun i => rfl) (fun i => rfl), ip_add_l, ip_add_l]
  have a : ip K (Zs K x) (fun i => x (i + 1)) (L + 5) = Rk K x L 2 := by
    show ip K _ _ (L + 4 + 1) = _; rw [ip_z1]; exact Rt K x L hz 2 4 _ (fun i => rfl)
  have b := Rg K x L hz 0 1 5 (fun i => x (i + 1)) (fun i => x (i + 1)) (fun i => rfl) (fun i => rfl)
  have c : ip K (fun i => x (i + 3)) (fun i => x (i + 1)) (L + 5) = K.add (Rk K x L 2) (K.neg (Bs K x 2 1)) := by
    rw [ip_comm]; exact Rg K x L hz 2 1 5 _ _ (fun i => rfl) (fun i => rfl)
  rw [a, b, c]; show K.add (K.mul (x 2) (x 0)) _ = _; lib_ring

include hz in
theorem f9 : ip K (Zs K (Zs K x)) (Zs K (Zs K (A1C.p3v K x))) (L + 6)
    = K.add (K.add (Rk K x L 3) (Rk K x L 3)) (K.add (K.add (Rk K x L 1) (Rk K x L 1)) (K.neg (K.add (K.mul (x 0) (x 1)) (K.mul (x 0) (x 1))))) := by
  show ip K _ _ (L + 4 + 1 + 1) = _; rw [ip_zz, ip_zz]; exact A1C.ip_p3 K x L hz

include hz in
theorem xr (v : Nat → R) (a d : Nat) : ip K x v (L + a + d) = ip K x v (L + a) :=
  ip_range K L x v a d (fun i hi => by rw [hz i (Nat.le_trans (Nat.le_add_right L a) hi)]; lib_ring)

include hz in
theorem f10 : ip K (Zs K x) (Zs K (Zs K (p2v K x))) (L + 6)
    = K.add (Rk K x L 3) (K.add (K.add (Rk K x L 1) (Rk K x L 1)) (K.neg (K.add (K.mul (x 0) (x 1)) (K.mul (x 0) (x 1))))) := by
  show ip K _ _ (L + 5 + 1) = _; rw [ip_zz, show L + 5 = L + 4 + 1 from rfl, xr K x L hz]; exact e10 K x L hz

include hz in
theorem f11 : ip K (Zs K (Zs K x)) (Zs K (Zs K (p2v K x))) (L + 6)
    = K.add (K.add (Rk K x L 2) (Rk K x L 2)) (K.add (Rk K x L 0) (K.neg (K.mul (x 0) (x 0)))) := by
  show ip K _ _ (L + 4 + 1 + 1) = _; rw [ip_zz, ip_zz]
  have e := e11 K x L hz
  rw [show L + 4 = L + 3 + 1 from rfl, ip_zz] at e
  rw [show L + 4 = L + 3 + 1 from rfl, xr K x L hz]; exact e

include hz in
theorem f12 : ip K (Zs K x) (Zs K (Zs K (A1C.p3v K x))) (L + 6)
    = K.add (K.add (K.mul (x 1) (x 3)) (K.add (K.mul (x 2) (K.add (x 2) (x 4))) (K.mul (x 3) (K.add (K.add (x 1) (x 3)) (x 5)))))
        (K.add (K.add (Rk K x L 4) (K.add (Rk K x L 2) (K.neg (Bs K x 2 2))))
          (K.add (K.add (Rk K x L 0) (K.neg (Bs K x 0 4))) (K.add (Rk K x L 2) (K.neg (Bs K x 2 4))))) := by
  show ip K _ _ (L + 5 + 1) = _; rw [ip_zz]; show ip K _ _ (L + 4 + 1) = _; rw [ip_1z]
  show ip K _ _ (L + 1 + 1 + 1 + 1) = _; rw [ip_head, ip_head, ip_head]
  rw [ip_ext K (fun i => x (i + 1 + 1 + 1 + 1)) (fun i => x (i + 4)) (fun i => A1C.p3v K x (i + 1 + 1 + 1))
    (fun d => K.add (K.add (K.add (x d) (x (d + 2))) (x (d + 4))) (x (d + 6))) (fun i => rfl) (fun i => rfl),
    ip_add_r, ip_add_r, ip_add_r]
  have a : ip K (fun i => x (i + 4)) x (L + 1) = Rk K x L 4 := by rw [ip_comm]; exact Rt K x L hz 4 1 _ (fun i => rfl)
  have b : ip K (fun i => x (i + 4)) (fun i => x (i + 2)) (L + 1) = K.add (Rk K x L 2) (K.neg (Bs K x 2 2)) := by
    rw [ip_comm]; exact Rg K x L hz 2 2 1 _ _ (fun i => rfl) (fun i => rfl)
  have c := Rg K x L hz 0 4 1 (fun i => x (i + 4)) (fun i => x (i + 4)) (fun i => rfl) (fun i => rfl)
  have d := Rg K x L hz 2 4 1 (fun i => x (i + 4)) (fun i => x (i + 6)) (fun i => rfl) (fun i => rfl)
  rw [a, b, c, d]
  show K.add (K.mul (x 1) (x 3)) (K.add (K.mul (x 2) (K.add (x 2) (x 4))) (K.add (K.mul (x 3) (K.add (K.add (x 1) (x 3)) (x 5))) _)) = _
  lib_ring

include hz in
theorem f13 : ip K (Zs K (Zs K (c1v K x))) x (L + 6)
    = K.add (Rk K x L 3) (K.add (Rk K x L 1) (K.neg (Bs K x 1 1))) := by
  show ip K _ _ (L + 5 + 1) = _; rw [ip_z1]; show ip K _ _ (L + 4 + 1) = _; rw [ip_z1]; unfold c1v; rw [ip_add_l]
  have a : ip K (Zs K x) (fun i => x (i + 1 + 1)) (L + 4) = Rk K x L 3 := by
    show ip K _ _ (L + 3 + 1) = _; rw [ip_z1]; exact Rt K x L hz 3 3 _ (fun i => rfl)
  rw [a, Rg K x L hz 1 1 4 _ _ (fun i => rfl) (fun i => rfl)]

include hz in
theorem f14 : ip K (Zs K (Zs K (c1v K x))) (fun i => x (i + 1)) (L + 6)
    = K.add (Rk K x L 4) (K.add (Rk K x L 2) (K.neg (Bs K x 2 1))) := by
  show ip K _ _ (L + 5 + 1) = _; rw [ip_z1]; show ip K _ _ (L + 4 + 1) = _; rw [ip_z1]; unfold c1v; rw [ip_add_l]
  have a : ip K (Zs K x) (fun i => x (i + 1 + 1 + 1)) (L + 4) = Rk K x L 4 := by
    show ip K _ _ (L + 3 + 1) = _; rw [ip_z1]; exact Rt K x L hz 4 3 _ (fun i => rfl)
  rw [a, Rg K x L hz 2 1 4 _ _ (fun i => rfl) (fun i => rfl)]

include hz in
theorem f16 : ip K x (Zs K (Zs K (p2v K x))) (L + 6)
    = K.add (K.mul (x 2) (x 2)) (K.add (Rk K x L 4) (K.add (K.add (Rk K x L 2) (K.neg (Bs K x 2 1))) (K.add (Rk K x L 0) (K.neg (Bs K x 0 3))))) := by
  show ip K _ _ (L + 5 + 1) = _; rw [ip_1z]; show ip K _ _ (L + 4 + 1) = _; rw [ip_1z]
  show ip K _ _ (L + 3 + 1) = _; rw [ip_head]
  rw [ip_ext K (fun i => x (i + 1 + 1 + 1)) (fun i => x (i + 3)) (fun i => p2v K x (i + 1)) (fun i => K.add (K.add (Zs K x i) (x (i + 1))) (x (i + 3)))
    (fun i => rfl) (fun i => rfl), ip_add_r, ip_add_r]
  have a : ip K (fun i => x (i + 3)) (Zs K x) (L + 3) = Rk K x L 4 := by
    show ip K _ _ (L + 2 + 1) = _; rw [ip_1z, ip_comm]; exact Rt K x L hz 4 2 _ (fun i => rfl)
  have b : ip K (fun i => x (i + 3)) (fun i => x (i + 1)) (L + 3) = K.add (Rk K x L 2) (K.neg (Bs K x 2 1)) := by
    rw [ip_comm]; exact Rg K x L hz 2 1 3 _ _ (fun i => rfl) (fun i => rfl)
  have c := Rg K x L hz 0 3 3 (fun i => x (i + 3)) (fun i => x (i + 3)) (fun i => rfl) (fun i => rfl)
  rw [a, b, c]; show K.add (K.mul (x 2) (x 2)) _ = _; lib_ring

include hz in
theorem f17 : ip K (Zs K x) (Zs K (Zs K (c1v K x))) (L + 6)
    = K.add (Rk K x L 2) (K.add (Rk K x L 0) (K.neg (Bs K x 0 1))) := by
  show ip K _ _ (L + 5 + 1) = _; rw [ip_zz]; show ip K _ _ (L + 4 + 1) = _; rw [ip_1z]; unfold c1v; rw [ip_add_r]
  have a : ip K (fun i => x (i + 1)) (Zs K x) (L + 4) = Rk K x L 2 := by
    show ip K _ _ (L + 3 + 1) = _; rw [ip_1z, ip_comm]; exact Rt K x L hz 2 3 _ (fun i => rfl)
  rw [a, Rg K x L hz 0 1 4 _ _ (fun i => rfl) (fun i => rfl)]

/-- iterated right shift -/
def Zsn : Nat → (Nat → R) → Nat → R
  | 0, f => f
  | a + 1, f => Zs K (Zsn a f)

include hz in
/-- ⟨S⁻ᵃx, Sᵇx⟩ = R_{a+b} (no boundary loss) -/
theorem ipZS : ∀ a b m, ip K (Zsn K a x) (fun i => x (i + b)) (L + a + m) = Rk K x L (a + b)
  | 0, b, m => by rw [Nat.add_zero, Nat.zero_add]; exact Rtail K x L hz b m
  | a + 1, b, m => by
    show ip K (Zs K (Zsn K a x)) (fun i => x (i + b)) (L + (a + 1) + m) = _
    rw [show L + (a + 1) + m = L + a + m + 1 by lib_nat, ip_z1]
    rw [ip_ext K _ (Zsn K a x) _ (fun i => x (i + (b + 1))) (fun _ => rfl) (fun i => by rw [show i + 1 + b = i + (b + 1) by lib_nat]),
      ipZS a (b + 1) m, show a + (b + 1) = a + 1 + b by lib_nat]

/-- the reflected row of width 4 -/
def p4v : Nat → R
  | 0 => x 4
  | 1 => K.add (x 3) (x 5)
  | 2 => K.add (K.add (x 2) (x 4)) (x 6)
  | 3 => K.add (K.add (K.add (x 1) (x 3)) (x 5)) (x 7)
  | d + 4 => K.add (K.add (K.add (K.add (x d) (x (d + 2))) (x (d + 4))) (x (d + 6))) (x (d + 8))

include hz in
theorem ip_p4 : ip K x (p4v K x) (L + 6)
    = K.add (K.add (K.add (K.mul (x 0) (x 4)) (K.mul (x 1) (K.add (x 3) (x 5))))
        (K.add (K.mul (x 2) (K.add (K.add (x 2) (x 4)) (x 6))) (K.mul (x 3) (K.add (K.add (K.add (x 1) (x 3)) (x 5)) (x 7)))))
      (K.add (K.add (Rk K x L 4) (K.add (Rk K x L 2) (K.neg (Bs K x 2 2))))
        (K.add (K.add (Rk K x L 0) (K.neg (Bs K x 0 4))) (K.add (K.add (Rk K x L 2) (K.neg (Bs K x 2 4))) (K.add (Rk K x L 4) (K.neg (Bs K x 4 4)))))) := by
  show ip K _ _ (L + 2 + 1 + 1 + 1 + 1) = _
  rw [ip_head, ip_head, ip_head, ip_head]
  rw [ip_ext K (fun i => x (i + 1 + 1 + 1 + 1)) (fun i => x (i + 4)) (fun i => p4v K x (i + 1 + 1 + 1 + 1))
    (fun d => K.add (K.add (K.add (K.add (x d) (x (d + 2))) (x (d + 4))) (x (d + 6))) (x (d + 8))) (fun i => rfl) (fun i => rfl),
    ip_add_r, ip_add_r, ip_add_r, ip_add_r]
  have a : ip K (fun i => x (i + 4)) x (L + 2) = Rk K x L 4 := by rw [ip_comm]; exact Rt K x L hz 4 2 _ (fun i => rfl)
  have b : ip K (fun i => x (i + 4)) (fun i => x (i + 2)) (L + 2) = K.add (Rk K x L 2) (K.neg (Bs K x 2 2)) := by
    rw [ip_comm]; exact Rg K x L hz 2 2 2 _ _ (fun i => rfl) (fun i => rfl)
  have c := Rg K x L hz 0 4 2 (fun i => x (i + 4)) (fun i => x (i + 4)) (fun i => rfl) (fun i => rfl)
  have d := Rg K x L hz 2 4 2 (fun i => x (i + 4)) (fun i => x (i + 6)) (fun i => rfl) (fun i => rfl)
  have e := Rg K x L hz 4 4 2 (fun i => x (i + 4)) (fun i => x (i + 8)) (fun i => rfl) (fun i => rfl)
  rw [a, b, c, d, e]
  show K.add (K.mul (x 0) (x 4)) (K.add (K.mul (x 1) (K.add (x 3) (x 5))) (K.add (K.mul (x 2) (K.add (K.add (x 2) (x 4)) (x 6)))
    (K.add (K.mul (x 3) (K.add (K.add (K.add (x 1) (x 3)) (x 5)) (x 7))) _))) = _
  lib_ring

end g

theorem psi4 (X : List R) : ∀ j, CgWindow.Psi K X j 4 = p4v K (HeatPair.co K X) j
  | 0 => by
    have := Psi_lo K X 0 4; rw [Nat.zero_add] at this; rw [this]
    show K.add K.zero (HeatPair.co K X (4 + 2 * 0)) = HeatPair.co K X 4; rw [show 4 + 2 * 0 = 4 from rfl]; lib_ring
  | 1 => by
    have := Psi_lo K X 1 3; rw [show 1 + 3 = 4 from rfl] at this; rw [this]
    show K.add (K.add K.zero (HeatPair.co K X (3 + 2 * 0))) (HeatPair.co K X (3 + 2 * 1)) = K.add (HeatPair.co K X 3) (HeatPair.co K X 5)
    rw [show 3 + 2 * 0 = 3 from rfl, show 3 + 2 * 1 = 5 from rfl]; lib_ring
  | 2 => by
    have := Psi_lo K X 2 2; rw [show 2 + 2 = 4 from rfl] at this; rw [this]
    show K.add (K.add (K.add K.zero (HeatPair.co K X (2 + 2 * 0))) (HeatPair.co K X (2 + 2 * 1))) (HeatPair.co K X (2 + 2 * 2))
      = K.add (K.add (HeatPair.co K X 2) (HeatPair.co K X 4)) (HeatPair.co K X 6)
    rw [show 2 + 2 * 0 = 2 from rfl, show 2 + 2 * 1 = 4 from rfl, show 2 + 2 * 2 = 6 from rfl]; lib_ring
  | 3 => by
    have := Psi_lo K X 3 1; rw [show 3 + 1 = 4 from rfl] at this; rw [this]
    show K.add (K.add (K.add (K.add K.zero (HeatPair.co K X (1 + 2 * 0))) (HeatPair.co K X (1 + 2 * 1))) (HeatPair.co K X (1 + 2 * 2))) (HeatPair.co K X (1 + 2 * 3))
      = K.add (K.add (K.add (HeatPair.co K X 1) (HeatPair.co K X 3)) (HeatPair.co K X 5)) (HeatPair.co K X 7)
    rw [show 1 + 2 * 0 = 1 from rfl, show 1 + 2 * 1 = 3 from rfl, show 1 + 2 * 2 = 5 from rfl, show 1 + 2 * 3 = 7 from rfl]; lib_ring
  | d + 4 => by
    have := Psi_hi K X 4 d; rw [show 4 + d = d + 4 by lib_nat] at this; rw [this]
    show K.add (K.add (K.add (K.add (K.add K.zero (HeatPair.co K X (d + 2 * 0))) (HeatPair.co K X (d + 2 * 1))) (HeatPair.co K X (d + 2 * 2)))
        (HeatPair.co K X (d + 2 * 3))) (HeatPair.co K X (d + 2 * 4))
      = K.add (K.add (K.add (K.add (HeatPair.co K X d) (HeatPair.co K X (d + 2))) (HeatPair.co K X (d + 4))) (HeatPair.co K X (d + 6))) (HeatPair.co K X (d + 8))
    rw [show d + 2 * 0 = d by lib_nat, show d + 2 * 1 = d + 2 by lib_nat, show d + 2 * 2 = d + 4 by lib_nat,
      show d + 2 * 3 = d + 6 by lib_nat, show d + 2 * 4 = d + 8 by lib_nat]; lib_ring

end A2Ip

#print axioms A2Ip.Rgen
#print axioms A2Ip.van_c1
#print axioms A2Ip.van_p2
#print axioms A2Ip.ip_range
#print axioms A2Ip.f1
#print axioms A2Ip.f2
#print axioms A2Ip.f3
#print axioms A2Ip.f4
#print axioms A2Ip.f5
#print axioms A2Ip.f6
#print axioms A2Ip.f7
#print axioms A2Ip.f8
#print axioms A2Ip.f9
#print axioms A2Ip.f10
#print axioms A2Ip.f11
#print axioms A2Ip.f12
#print axioms A2Ip.f13
#print axioms A2Ip.f14
#print axioms A2Ip.f16
#print axioms A2Ip.f17
#print axioms A2Ip.ip_p4
#print axioms A2Ip.psi4
#print axioms A2Ip.van_x
#print axioms A2Ip.van_zs
#print axioms A2Ip.mul_van_l
#print axioms A2Ip.mul_van_r
#print axioms A2Ip.Rg
#print axioms A2Ip.Rt
#print axioms A2Ip.xr
#print axioms A2Ip.ipZS
