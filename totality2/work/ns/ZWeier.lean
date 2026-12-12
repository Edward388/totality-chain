/-
  ns/ZWeier.lean — T37 map step 2½D-H1 (piece -4e): the ratio product of ZH1Bound turned into a budget bound.
  Over an ordered ring, with c ≥ 0, 0 ≤ y_t, y_t ≤ c and S_T = Σ_{t<T} y_t ≤ c:
    weier       c^n (c − S_n) ≤ c · Π_{t<n} (c − y_t)                    (Weierstrass product inequality)
    weier_final Π(c − y_t)·Z_T ≤ Π(c + y_t)·Z_0, Z ≥ 0
                ⇒ (c^T (c − S_T))² · Z_T ≤ c² · (c²)^T · Z_0
  (Π(c − y)Π(c + y) = Π(c² − y²) ≤ (c²)^T.) Applied to ns/ZH1Bound with c = 2ν, y_t = 2G_t:
    z_h1_budget  (2ν)^T (2ν − 2ΣG_t) squared times Z_T ≤ (2ν)² ((2ν)²)^T Z_0,
  so the vertical H¹ mass stays bounded by its initial value as long as the planar budget Σ G_t is below ν.
    sumN, prod_const, sum_nn, le_mul_left', sq_mono, prod_le, prod_mul, weier, weier_final, gz_nn, zz_nn,
    z_h1_budget
  Lean 4 core plus ns/ZH1Bound. Proofs by hand.
-/
import ns.ZH1Bound

namespace ZWeier
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ForceSob
  ModeCount CubeCount ForceUniform NormCompare EnstGalerkin ForceTwoScale ForceSobW CastZAdd WeightH2 LatticeSum
  LatticeBound LatticeStep LatticeStep2 LatticeSum2 LatticeBound2 LatticeTail4 EnstGronwall ZH1Bound

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K)

def sumN (f : Nat → R) : Nat → R
  | 0 => K.zero
  | n + 1 => K.add (f n) (sumN f n)

theorem prod_const (x : R) : ∀ n, prodN K (fun _ => x) n = pwr K x n
  | 0 => rfl
  | n + 1 => congrArg (K.mul x) (prod_const x n)

theorem sum_nn (f : Nat → R) (hf : ∀ n, O.nn (f n)) : ∀ n, O.nn (sumN K f n)
  | 0 => O.nn_zero
  | n + 1 => O.nn_add _ _ (hf n) (sum_nn f hf n)

theorem le_mul_left' {x y : R} (z : R) (h : Le K O.toCone x y) (hz : O.nn z) :
    Le K O.toCone (K.mul z x) (K.mul z y) := by
  cases h with
  | intro d hd => exact ⟨K.mul z d, O.nn_mul _ _ hz hd.1, by rw [← hd.2]; lib_ring⟩

theorem nn_of_le {x y : R} (hx : O.nn x) (h : Le K O.toCone x y) : O.nn y := by
  cases h with
  | intro d hd => exact hd.2 ▸ O.nn_add _ _ hx hd.1

/-- 0 ≤ u ≤ v ⇒ u² ≤ v². -/
theorem sq_mono {u v : R} (hu : O.nn u) (h : Le K O.toCone u v) : Le K O.toCone (K.mul u u) (K.mul v v) := by
  cases h with
  | intro d hd =>
    exact ⟨K.mul d (K.add (K.add u u) d), O.nn_mul _ _ hd.1 (O.nn_add _ _ (O.nn_add _ _ hu hu) hd.1),
      by rw [← hd.2]; lib_ring⟩

theorem prod_le (f g : Nat → R) (hf : ∀ t, O.nn (f t)) (h : ∀ t, Le K O.toCone (f t) (g t)) :
    ∀ n, Le K O.toCone (prodN K f n) (prodN K g n)
  | 0 => le_refl' K O.toCone _
  | n + 1 => by
    have hg : ∀ t, O.nn (g t) := fun t => nn_of_le K O (hf t) (h t)
    exact le_trans' K O.toCone _ _ _ (le_mul_left' K O (f n) (prod_le f g hf h n) (hf n))
      (le_mul_right' K O.toCone (h n) (prod_nn K O g hg n))

theorem prod_mul (f g : Nat → R) : ∀ n, prodN K (fun t => K.mul (f t) (g t)) n = K.mul (prodN K f n) (prodN K g n)
  | 0 => by show K.one = K.mul K.one K.one; lib_ring
  | n + 1 => by
    show K.mul (K.mul (f n) (g n)) (prodN K (fun t => K.mul (f t) (g t)) n)
      = K.mul (K.mul (f n) (prodN K f n)) (K.mul (g n) (prodN K g n))
    rw [prod_mul f g n]
    generalize prodN K f n = P
    generalize prodN K g n = Q
    lib_ring

/-- **Weierstrass product inequality**, homogeneous form. -/
theorem weier (c : R) (y : Nat → R) (hc : O.nn c) (hy : ∀ t, O.nn (y t)) (hyc : ∀ t, O.nn (K.add c (K.neg (y t)))) :
    ∀ n, Le K O.toCone (K.mul (pwr K c n) (K.add c (K.neg (sumN K y n))))
      (K.mul c (prodN K (fun t => K.add c (K.neg (y t))) n))
  | 0 => ⟨K.zero, O.nn_zero, by show K.add (K.mul K.one (K.add c (K.neg K.zero))) K.zero = K.mul c K.one; lib_ring⟩
  | n + 1 => by
    have ih := weier c y hc hy hyc n
    have hp : O.nn (pwr K c n) := pwr_nn K O c hc n
    have hs : O.nn (sumN K y n) := sum_nn K O y hy n
    have s1 : Le K O.toCone (K.mul (pwr K c (n + 1)) (K.add c (K.neg (sumN K y (n + 1)))))
        (K.mul (K.add c (K.neg (y n))) (K.mul (pwr K c n) (K.add c (K.neg (sumN K y n))))) := by
      refine ⟨K.mul (pwr K c n) (K.mul (y n) (sumN K y n)), O.nn_mul _ _ hp (O.nn_mul _ _ (hy n) hs), ?_⟩
      show K.add (K.mul (K.mul c (pwr K c n)) (K.add c (K.neg (K.add (y n) (sumN K y n)))))
          (K.mul (pwr K c n) (K.mul (y n) (sumN K y n)))
        = K.mul (K.add c (K.neg (y n))) (K.mul (pwr K c n) (K.add c (K.neg (sumN K y n))))
      generalize pwr K c n = p
      generalize sumN K y n = S
      generalize y n = w
      lib_ring
    have s2 := le_mul_left' K O (K.add c (K.neg (y n))) ih (hyc n)
    have e : K.mul (K.add c (K.neg (y n))) (K.mul c (prodN K (fun t => K.add c (K.neg (y t))) n))
        = K.mul c (prodN K (fun t => K.add c (K.neg (y t))) (n + 1)) := by
      show _ = K.mul c (K.mul (K.add c (K.neg (y n))) (prodN K (fun t => K.add c (K.neg (y t))) n))
      generalize prodN K (fun t => K.add c (K.neg (y t))) n = P
      generalize y n = w
      lib_ring
    rw [e] at s2
    exact le_trans' K O.toCone _ _ _ s1 s2

/-- **Budget form of the ratio bound.** -/
theorem weier_final (c : R) (y : Nat → R) (Z0 ZT : R) (T : Nat) (hc : O.nn c) (hy : ∀ t, O.nn (y t))
    (hyc : ∀ t, O.nn (K.add c (K.neg (y t)))) (hS : O.nn (K.add c (K.neg (sumN K y T))))
    (hZ0 : O.nn Z0) (hZT : O.nn ZT)
    (h : Le K O.toCone (K.mul (prodN K (fun t => K.add c (K.neg (y t))) T) ZT)
      (K.mul (prodN K (fun t => K.add c (y t)) T) Z0)) :
    Le K O.toCone
      (K.mul (K.mul (K.mul (pwr K c T) (K.add c (K.neg (sumN K y T)))) (K.mul (pwr K c T) (K.add c (K.neg (sumN K y T))))) ZT)
      (K.mul (K.mul (K.mul c c) (pwr K (K.mul c c) T)) Z0) := by
  have hu : O.nn (K.mul (pwr K c T) (K.add c (K.neg (sumN K y T)))) := O.nn_mul _ _ (pwr_nn K O c hc T) hS
  have hPa : O.nn (prodN K (fun t => K.add c (K.neg (y t))) T) := prod_nn K O _ hyc T
  -- (c^T (c − S))² Z_T ≤ (c Πa)² Z_T
  have s1 := le_mul_right' K O.toCone (sq_mono K O hu (weier K O c y hc hy hyc T)) hZT
  -- (c Πa)² Z_T = (c c Πa)(Πa Z_T) ≤ (c c Πa)(Πb Z_0)
  have s2 := le_mul_left' K O (K.mul (K.mul c c) (prodN K (fun t => K.add c (K.neg (y t))) T)) h
    (O.nn_mul _ _ (O.nn_sq c) hPa)
  have e2 : K.mul (K.mul (K.mul c (prodN K (fun t => K.add c (K.neg (y t))) T))
        (K.mul c (prodN K (fun t => K.add c (K.neg (y t))) T))) ZT
      = K.mul (K.mul (K.mul c c) (prodN K (fun t => K.add c (K.neg (y t))) T))
        (K.mul (prodN K (fun t => K.add c (K.neg (y t))) T) ZT) := by
    generalize prodN K (fun t => K.add c (K.neg (y t))) T = P
    lib_ring
  rw [← e2] at s2
  -- Πa Πb = Π(ab) ≤ Π(c c) = (c c)^T
  have hab : ∀ t, Le K O.toCone (K.mul (K.add c (K.neg (y t))) (K.add c (y t))) (K.mul c c) := fun t =>
    ⟨K.mul (y t) (y t), O.nn_sq _, by generalize y t = w; lib_ring⟩
  have hab0 : ∀ t, O.nn (K.mul (K.add c (K.neg (y t))) (K.add c (y t))) := fun t =>
    O.nn_mul _ _ (hyc t) (O.nn_add _ _ hc (hy t))
  have s3 := prod_le K O _ _ hab0 hab T
  rw [prod_mul K, prod_const K] at s3
  have s4 := le_mul_right' K O.toCone (le_mul_left' K O (K.mul c c) s3 (O.nn_sq c)) hZ0
  have e4 : K.mul (K.mul (K.mul c c) (K.mul (prodN K (fun t => K.add c (K.neg (y t))) T) (prodN K (fun t => K.add c (y t)) T))) Z0
      = K.mul (K.mul (K.mul c c) (prodN K (fun t => K.add c (K.neg (y t))) T))
        (K.mul (prodN K (fun t => K.add c (y t)) T) Z0) := by
    generalize prodN K (fun t => K.add c (K.neg (y t))) T = P
    generalize prodN K (fun t => K.add c (y t)) T = Q
    lib_ring
  rw [e4] at s4
  exact le_trans' K O.toCone _ _ _ (le_trans' K O.toCone _ _ _ s1 s2) s4

end Gen

section App
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

theorem gz_nn (l : List I) (kz : I → Mode) (ι h : R) (hh : O.nn h) (Kc : Nat) (s : I → V3 R) :
    O.nn (Gz K inv l kz ι h Kc s) := by
  have hw : ∀ p, O.nn (wt K kz p) := fun p => dot3_nn K O.toCone _
  exact O.nn_mul _ _ hh (O.nn_mul _ _ (O.nn_sq ι) (O.nn_mul _ _
      (O.nn_add _ _ (ForceBound.lsum_nn K O.toCone _ (fun p => O.nn_mul _ _ (hw p) (dot3_nn K O.toCone _)) l)
        (O.nn_mul _ _ (O.nn_sq _)
          (ForceBound.lsum_nn K O.toCone _ (fun p => O.nn_mul _ _ (O.nn_sq _) (dot3_nn K O.toCone _)) l)))
      (O.nn_add _ _ (O.nn_mul _ _ (RatModel.nn_cast K O.toCone 108) (RatModel.nn_cast K O.toCone (Kc + 1)))
        (O.nn_mul _ _ (RatModel.nn_cast K O.toCone 108) (RatModel.nn_cast K O.toCone (Kc + 2))))))

theorem zz_nn (l : List I) (kz : I → Mode) (b : I → V3 R) : O.nn (Zz K l kz b) :=
  ForceBound.lsum_nn K O.toCone _ (fun _ => O.nn_mul _ _ (dot3_nn K O.toCone _) (O.nn_sq _)) l

include mul_inv h10 in
/-- **Vertical H¹ bound by the planar budget.** With G_t the planar rate of ZH1Bound and S_T = Σ_{t<T} 2G_t ≤ 2ν:
    ((2ν)^T (2ν − S_T))² · Z_T ≤ (2ν)² ((2ν)²)^T · Z_0. -/
theorem z_h1_budget (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (ι h ν : R) (hh : O.nn h) (hν : O.nn ν) (κ : I → R) (a : Nat → I → V3 R) (Kc M : Nat)
    (hKM : Kc + 1 ≤ M) (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1) (hk : ∀ q, (kv K kz q).z = K.zero)
    (st : ∀ t r, PlanarCN.StepV K h ν (wt K kz r) (a (t + 1) r) (a t r)
      (LerayProj.proj K (κ r) (kv K kz r) (Nl K l (TriadSparse.delta K kz) ι (kv K kz)
        (fun p => add3 K (a (t + 1) p) (a t p)) (fun p => add3 K (a (t + 1) p) (a t p)) r)))
    (hsmall : ∀ t, O.nn (K.add (K.add ν ν) (K.neg (K.add (Gz K inv l kz ι h Kc (fun p => add3 K (a (t + 1) p) (a t p)))
      (Gz K inv l kz ι h Kc (fun p => add3 K (a (t + 1) p) (a t p)))))))
    (T : Nat)
    (hbud : O.nn (K.add (K.add ν ν) (K.neg (sumN K (fun t => K.add (Gz K inv l kz ι h Kc (fun p => add3 K (a (t + 1) p) (a t p)))
      (Gz K inv l kz ι h Kc (fun p => add3 K (a (t + 1) p) (a t p)))) T)))) :
    Le K O.toCone
      (K.mul (K.mul (K.mul (pwr K (K.add ν ν) T) (K.add (K.add ν ν) (K.neg (sumN K (fun t =>
          K.add (Gz K inv l kz ι h Kc (fun p => add3 K (a (t + 1) p) (a t p))) (Gz K inv l kz ι h Kc (fun p => add3 K (a (t + 1) p) (a t p)))) T))))
        (K.mul (pwr K (K.add ν ν) T) (K.add (K.add ν ν) (K.neg (sumN K (fun t =>
          K.add (Gz K inv l kz ι h Kc (fun p => add3 K (a (t + 1) p) (a t p))) (Gz K inv l kz ι h Kc (fun p => add3 K (a (t + 1) p) (a t p)))) T)))))
        (Zz K l kz (a T)))
      (K.mul (K.mul (K.mul (K.add ν ν) (K.add ν ν)) (pwr K (K.mul (K.add ν ν) (K.add ν ν)) T)) (Zz K l kz (a 0))) :=
  weier_final K O (K.add ν ν)
    (fun t => K.add (Gz K inv l kz ι h Kc (fun p => add3 K (a (t + 1) p) (a t p))) (Gz K inv l kz ι h Kc (fun p => add3 K (a (t + 1) p) (a t p))))
    (Zz K l kz (a 0)) (Zz K l kz (a T)) T (O.nn_add _ _ hν hν)
    (fun _ => O.nn_add _ _ (gz_nn K O inv l kz ι h hh Kc _) (gz_nn K O inv l kz ι h hh Kc _))
    hsmall hbud (zz_nn K O l kz _) (zz_nn K O l kz _)
    (z_h1_bound K O inv mul_inv h10 l kz hd h1 ι h ν hh κ a Kc M hKM hM hk st hsmall T)

end App

end ZWeier

#print axioms ZWeier.prod_const
#print axioms ZWeier.sum_nn
#print axioms ZWeier.le_mul_left'
#print axioms ZWeier.nn_of_le
#print axioms ZWeier.sq_mono
#print axioms ZWeier.prod_le
#print axioms ZWeier.prod_mul
#print axioms ZWeier.weier
#print axioms ZWeier.weier_final
#print axioms ZWeier.gz_nn
#print axioms ZWeier.zz_nn
#print axioms ZWeier.z_h1_budget
