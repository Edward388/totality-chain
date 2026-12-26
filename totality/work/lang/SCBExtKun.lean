/-
  lang/SCBExtKun — SC_MAP step S4e on the exterior model (class-level Künneth for abelian varieties). For
  A × B with g_1 + g_2 factors, a basis vector of A × B is a digit list s ++ t (lang/SCBExtMul), and the pull-backs
  are p_1^* e_s = e_(s ++ 0^(g_2)), p_2^* e_t = e_(0^(g_1) ++ t). Then the cross product is exactly the basis vector:
      p_1^* e_s · p_2^* e_t = e_(s ++ t)                     (kun_cross: Koszul coefficient 1, digit list s ++ t)
      p_2^* e_t · p_1^* e_s = (−1)^(deg s · deg t) e_(s ++ t)                                   (kun_swap)
  so H^*(A × B) = H^*(A) ⊗ H^*(B) on classes, with the graded sign. Digits are valid (vd: below 4, ok4).
    vd, ok4, zs, zmul, zadd, D_zs, D_app_zs, D_zs_app, pm_a0, pr_a0, pm_0b, pr_0b, zs_left, kun_cross, kun_swap
  Lean 4 core plus lang/SCBExtMul; proofs by hand (lib_ring), no axioms.
-/
import lang.SCBExtMul

namespace SCBExtKun

open DetChain LibRing SCBExtMul

/-- valid digits 0, 1, 2, 3. -/
def vd : Nat → Bool
  | 0 => true
  | 1 => true
  | 2 => true
  | 3 => true
  | _ + 4 => false

def ok4 : List Nat → Prop
  | [] => True
  | a :: s => vd a = true ∧ ok4 s

/-- the digit list 0^n (the unit class of n factors). -/
def zs : Nat → List Nat
  | 0 => []
  | n + 1 => 0 :: zs n

theorem zmul : ∀ n : Nat, 0 * n = 0
  | 0 => rfl
  | n + 1 => by
    show 0 * n + 0 = 0
    rw [zmul n]

theorem zadd : ∀ n : Nat, 0 + n = n
  | 0 => rfl
  | n + 1 => by
    show (0 + n) + 1 = n + 1
    rw [zadd n]

theorem D_zs : ∀ n, D (zs n) = 0
  | 0 => rfl
  | n + 1 => by
    show dgd 0 + D (zs n) = 0
    rw [D_zs n]
    rfl

theorem D_app_zs (n : Nat) : ∀ s : List Nat, D (s ++ zs n) = D s
  | [] => D_zs n
  | a :: s => by
    show dgd a + D (s ++ zs n) = dgd a + D s
    rw [D_app_zs n s]

theorem D_zs_app (t : List Nat) : ∀ n, D (zs n ++ t) = D t
  | 0 => rfl
  | n + 1 => by
    show dgd 0 + D (zs n ++ t) = D t
    rw [D_zs_app t n]
    exact zadd (D t)

theorem pr_a0 : ∀ a, vd a = true → pr a 0 = a
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | _ + 4, h => by cases h

theorem pr_0b : ∀ b, vd b = true → pr 0 b = b
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | _ + 4, h => by cases h

section
variable {R : Type} (K : CRing R)

theorem pm_a0 : ∀ a, vd a = true → pm K a 0 = K.one
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | _ + 4, h => by cases h

theorem pm_0b : ∀ b, vd b = true → pm K 0 b = K.one
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | _ + 4, h => by cases h

/-- e_(0^n) · e_t = e_t. -/
theorem zs_left : ∀ t : List Nat, ok4 t → bmS K (zs t.length) t = K.one ∧ bmL (zs t.length) t = t
  | [], _ => ⟨rfl, rfl⟩
  | b :: t, ht => by
    have ih := zs_left t ht.2
    constructor
    · show K.mul (K.mul (pm K 0 b) (par K (D (zs t.length) * dgd b))) (bmS K (zs t.length) t) = K.one
      rw [ih.1, pm_0b K b ht.1, D_zs, zmul]
      show K.mul (K.mul K.one K.one) K.one = K.one
      lib_ring
    · show pr 0 b :: bmL (zs t.length) t = b :: t
      rw [ih.2, pr_0b b ht.1]

/-- **p_1^* e_s · p_2^* e_t = e_(s ++ t).** -/
theorem kun_cross (t : List Nat) (ht : ok4 t) : ∀ s : List Nat, ok4 s →
    bmS K (s ++ zs t.length) (zs s.length ++ t) = K.one ∧ bmL (s ++ zs t.length) (zs s.length ++ t) = s ++ t
  | [], _ => zs_left K t ht
  | a :: s, hs => by
    have ih := kun_cross t ht s hs.2
    constructor
    · show K.mul (K.mul (pm K a 0) (par K (D (s ++ zs t.length) * dgd 0)))
          (bmS K (s ++ zs t.length) (zs s.length ++ t)) = K.one
      rw [ih.1, pm_a0 K a hs.1]
      show K.mul (K.mul K.one K.one) K.one = K.one
      lib_ring
    · show pr a 0 :: bmL (s ++ zs t.length) (zs s.length ++ t) = a :: (s ++ t)
      rw [ih.2, pr_a0 a hs.1]

/-- **p_2^* e_t · p_1^* e_s = (−1)^(deg s · deg t) e_(s ++ t).** -/
theorem kun_swap (s t : List Nat) (hs : ok4 s) (ht : ok4 t) :
    bmS K (zs s.length ++ t) (s ++ zs t.length) = par K (D s * D t)
      ∧ bmL (zs s.length ++ t) (s ++ zs t.length) = s ++ t := by
  have c := kun_cross K t ht s hs
  constructor
  · rw [bm_comm K (s ++ zs t.length) (zs s.length ++ t), c.1, D_app_zs, D_zs_app]
    lib_ring
  · rw [bmL_comm (s ++ zs t.length) (zs s.length ++ t)]
    exact c.2

end

end SCBExtKun

#print axioms SCBExtKun.vd
#print axioms SCBExtKun.ok4
#print axioms SCBExtKun.zs
#print axioms SCBExtKun.zmul
#print axioms SCBExtKun.zadd
#print axioms SCBExtKun.D_zs
#print axioms SCBExtKun.D_app_zs
#print axioms SCBExtKun.D_zs_app
#print axioms SCBExtKun.pm_a0
#print axioms SCBExtKun.pr_a0
#print axioms SCBExtKun.pm_0b
#print axioms SCBExtKun.pr_0b
#print axioms SCBExtKun.zs_left
#print axioms SCBExtKun.kun_cross
#print axioms SCBExtKun.kun_swap
