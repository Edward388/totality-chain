/-
  ym/HomogT — T45, G35b-2 (step C1): transpose symmetry of the representation matrices, on values:
    Σ_k C(n,k) (Σ_m Mat(A)_{mk} X^m Y^{n−m}) Z^k W^{n−k} = (Z ℓ₁^A(X,Y) + W ℓ₂^A(X,Y))ⁿ
                                                        = Σ_m C(n,m) (Σ_k Mat(Aᵀ)_{km} Z^k W^{n−k}) X^m Y^{n−m}.
  Lean 4 core only, no axioms.
-/
import ym.HomogId

namespace HomogT

open DetChain LibRing LibSum Homog HomogId

variable {R : Type} (K : CRing R)

theorem hev_congr (n : Nat) (c d : Nat → R) (h : ∀ k, k < n + 1 → c k = d k) (Z W : R) :
    hev K n c Z W = hev K n d Z W := by
  unfold hev
  apply sum_ext_mem; intro k hk
  show K.mul (c k) _ = K.mul (d k) _; rw [h k (LibBinom.mem_rng hk)]

theorem mul_sumK {A : Type} (c : R) (f : A → R) (l : List A) :
    K.mul c (sum (toSemi K) f l) = sum (toSemi K) (fun a => K.mul c (f a)) l := mul_sum (toSemi K) c f l

def tr2 (A : M2 R) : M2 R := ⟨A.p1, A.p2, A.q1, A.q2⟩

/-- the bilinear generating function, as a hev in (Z, W) -/
theorem gen_left (A : M2 R) (n : Nat) (X Y Z W : R) :
    hev K n (fun k => K.mul (castN K (LibBinom.C n k)) (hev K n (fun m => Mat K A n m k) X Y)) Z W
      = pw K (K.add (K.mul (l1 K A X Y) Z) (K.mul (l2 K A X Y) W)) n := by
  rw [lin_pow]
  apply hev_congr; intro k hk
  rw [hev_Mat K A n k hk]
  rfl

/-- **transpose symmetry on values** -/
theorem gen_sym (A : M2 R) (n : Nat) (X Y Z W : R) :
    hev K n (fun k => K.mul (castN K (LibBinom.C n k)) (hev K n (fun m => Mat K A n m k) X Y)) Z W
      = hev K n (fun m => K.mul (castN K (LibBinom.C n m)) (hev K n (fun k => Mat K (tr2 A) n k m) Z W)) X Y := by
  rw [gen_left, gen_left]
  unfold l1 l2 tr2
  dsimp only
  have e : K.add (K.mul (K.add (K.mul A.p1 X) (K.mul A.q1 Y)) Z) (K.mul (K.add (K.mul A.p2 X) (K.mul A.q2 Y)) W)
      = K.add (K.mul (K.add (K.mul A.p1 Z) (K.mul A.p2 W)) X) (K.mul (K.add (K.mul A.q1 Z) (K.mul A.q2 W)) Y) := by lib_ring
  rw [e]

/-- **transpose symmetry of the coefficients**: C(n,k)·Mat(A)_{mk} = C(n,m)·Mat(Aᵀ)_{km} (integral domain, n + 1
  distinct points). -/
theorem mat_tr (n : Nat) (pts : List R) (hI : IdThm K n pts) (A : M2 R)
    (m k : Nat) (hm : m < n + 1) (hk : k < n + 1) :
    K.mul (castN K (LibBinom.C n k)) (Mat K A n m k) = K.mul (castN K (LibBinom.C n m)) (Mat K (tr2 A) n k m) := by
  -- step 1: for each X ∈ pts, the Z-coefficients agree
  have step1 : ∀ X, X ∈ pts → ∀ k, k < n + 1 →
      K.mul (castN K (LibBinom.C n k)) (hev K n (fun m => Mat K A n m k) X K.one)
        = hev K n (fun m => K.mul (castN K (LibBinom.C n m)) (Mat K (tr2 A) n k m)) X K.one := by
    intro X _
    apply hI
    intro Z _
    rw [gen_sym]
    -- RHS: Σ_m (C(n,m) Σ_k T_{km} Z^k) X^m  =  Σ_k (Σ_m C(n,m) T_{km} X^m) Z^k
    have e1 : hev K n (fun m => K.mul (castN K (LibBinom.C n m)) (hev K n (fun k => Mat K (tr2 A) n k m) Z K.one)) X K.one
        = sum (toSemi K) (fun m => K.mul (K.mul (castN K (LibBinom.C n m)) (K.mul (pw K X m) (pw K K.one (n - m))))
            (hev K n (fun k => Mat K (tr2 A) n k m) Z K.one)) (rng (n + 1)) := by
      unfold hev
      apply sum_ext; intro m
      show K.mul (K.mul _ (sum (toSemi K) _ _)) _ = K.mul (K.mul _ _) (sum (toSemi K) _ _); lib_ring
    rw [e1, ← hev_lin]
    apply hev_congr; intro j _
    unfold hev
    apply sum_ext; intro m
    show K.mul (K.mul (castN K (LibBinom.C n m)) (K.mul (pw K X m) (pw K K.one (n - m)))) (Mat K (tr2 A) n j m)
      = K.mul (K.mul (castN K (LibBinom.C n m)) (Mat K (tr2 A) n j m)) (K.mul (pw K X m) (pw K K.one (n - m)))
    lib_ring
  -- step 2: identity theorem in X
  have h2 := hI (fun m => K.mul (castN K (LibBinom.C n k)) (Mat K A n m k))
    (fun m => K.mul (castN K (LibBinom.C n m)) (Mat K (tr2 A) n k m))
    (fun X hX => by
      rw [← step1 X hX k hk]
      unfold hev
      rw [mul_sumK]
      apply sum_ext; intro m
      show K.mul (K.mul (castN K (LibBinom.C n k)) (Mat K A n m k)) (K.mul (pw K X m) (pw K K.one (n - m)))
        = K.mul (castN K (LibBinom.C n k)) (K.mul (Mat K A n m k) (K.mul (pw K X m) (pw K K.one (n - m))))
      lib_ring) m hm
  exact h2

end HomogT

#print axioms HomogT.gen_left
#print axioms HomogT.gen_sym
#print axioms HomogT.mat_tr
