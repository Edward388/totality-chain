/-
  lang/SCBExtMmLam — SC_MAP step B6 on the exterior model (the isogeny pullback and the Lefschetz pair on coefficient
  functions). With [c]^* acting on a coefficient function f by ([c]^* f)(s) = c^(deg s) f(s) (mmF), the operators L and
  Λ of lang/SCBExtSl2 satisfy
      Λ([c]^* f) = c^2 [c]^*(Λ f),   c^2 L([c]^* f) = [c]^*(L f)                                (lam_mm, l_mm)
  i.e. Λ [c]^* = c^2 [c]^* Λ and c^2 L [c]^* = [c]^* L: both L and Λ shift the c^k-eigenspaces of [c]^* by two, as
  the Lieberman description of Λ through [c]-eigenprojectors needs.
    mmF, aΛ_smul, aL_smul, Λg_smul, Lg_smul, aΛ_mm, aL_mm, lam_mm, l_mm
  Lean 4 core plus lang/SCBExtMm and lang/SCBExtSl2; proofs by hand (lib_ring), no axioms.
-/
import lang.SCBExtMm
import lang.SCBExtSl2

namespace SCBExtMmLam

open DetChain LibRing SCBExtMul SCBExtEnc SCBExtMm SCBExtSl2

section
variable {R : Type} (K : CRing R)

/-- the pullback [c]^* on coefficient functions: s ↦ c^(deg s) f(s). -/
def mmF (c : R) (f : List Nat → R) (s : List Nat) : R := K.mul (cpw K c (D s)) (f s)

theorem aΛ_smul (k : R) (h : List Nat → R) : ∀ d t, aΛ K (fun u => K.mul k (h u)) d t = K.mul k (aΛ K h d t)
  | 0, _ => rfl
  | 1, _ => by
    show K.zero = K.mul k K.zero
    lib_ring
  | 2, _ => by
    show K.zero = K.mul k K.zero
    lib_ring
  | 3, _ => by
    show K.zero = K.mul k K.zero
    lib_ring
  | _ + 4, _ => by
    show K.zero = K.mul k K.zero
    lib_ring

theorem aL_smul (k : R) (h : List Nat → R) : ∀ d t, aL K (fun u => K.mul k (h u)) d t = K.mul k (aL K h d t)
  | 0, _ => by
    show K.zero = K.mul k K.zero
    lib_ring
  | 1, _ => by
    show K.zero = K.mul k K.zero
    lib_ring
  | 2, _ => by
    show K.zero = K.mul k K.zero
    lib_ring
  | 3, _ => rfl
  | _ + 4, _ => by
    show K.zero = K.mul k K.zero
    lib_ring

theorem Λg_smul (k : R) : ∀ g (h : List Nat → R) t, Λg K g (fun u => K.mul k (h u)) t = K.mul k (Λg K g h t)
  | 0, _, _ => by
    show K.zero = K.mul k K.zero
    lib_ring
  | _ + 1, _, [] => by
    show K.zero = K.mul k K.zero
    lib_ring
  | g + 1, h, d :: t => by
    show K.add (aΛ K (fun u => K.mul k (h u)) d t) (Λg K g (fun u => K.mul k (h (d :: u))) t)
      = K.mul k (K.add (aΛ K h d t) (Λg K g (fun u => h (d :: u)) t))
    have e2 : Λg K g (fun u => K.mul k (h (d :: u))) t = K.mul k (Λg K g (fun u => h (d :: u)) t) :=
      Λg_smul k g (fun u => h (d :: u)) t
    rw [aΛ_smul K k h d t, e2]
    lib_ring

theorem Lg_smul (k : R) : ∀ g (h : List Nat → R) t, Lg K g (fun u => K.mul k (h u)) t = K.mul k (Lg K g h t)
  | 0, _, _ => by
    show K.zero = K.mul k K.zero
    lib_ring
  | _ + 1, _, [] => by
    show K.zero = K.mul k K.zero
    lib_ring
  | g + 1, h, d :: t => by
    show K.add (aL K (fun u => K.mul k (h u)) d t) (Lg K g (fun u => K.mul k (h (d :: u))) t)
      = K.mul k (K.add (aL K h d t) (Lg K g (fun u => h (d :: u)) t))
    have e2 : Lg K g (fun u => K.mul k (h (d :: u))) t = K.mul k (Lg K g (fun u => h (d :: u)) t) :=
      Lg_smul k g (fun u => h (d :: u)) t
    rw [aL_smul K k h d t, e2]
    lib_ring

theorem aΛ_mm (c : R) (f : List Nat → R) : ∀ d t,
    aΛ K (mmF K c f) d t = K.mul (K.mul c c) (K.mul (cpw K c (D (d :: t))) (aΛ K f d t))
  | 0, t => by
    show K.mul (cpw K c (dgd 3 + D t)) (f (3 :: t)) = K.mul (K.mul c c) (K.mul (cpw K c (dgd 0 + D t)) (f (3 :: t)))
    rw [cpw_add K c (D t) (dgd 3), cpw_add K c (D t) (dgd 0)]
    show K.mul (K.mul (K.mul c (K.mul c K.one)) (cpw K c (D t))) (f (3 :: t))
      = K.mul (K.mul c c) (K.mul (K.mul K.one (cpw K c (D t))) (f (3 :: t)))
    lib_ring
  | 1, t => by
    show K.zero = K.mul (K.mul c c) (K.mul (cpw K c (D (1 :: t))) K.zero)
    lib_ring
  | 2, t => by
    show K.zero = K.mul (K.mul c c) (K.mul (cpw K c (D (2 :: t))) K.zero)
    lib_ring
  | 3, t => by
    show K.zero = K.mul (K.mul c c) (K.mul (cpw K c (D (3 :: t))) K.zero)
    lib_ring
  | n + 4, t => by
    show K.zero = K.mul (K.mul c c) (K.mul (cpw K c (D ((n + 4) :: t))) K.zero)
    lib_ring

theorem aL_mm (c : R) (f : List Nat → R) : ∀ d t,
    K.mul (K.mul c c) (aL K (mmF K c f) d t) = K.mul (cpw K c (D (d :: t))) (aL K f d t)
  | 0, t => by
    show K.mul (K.mul c c) K.zero = K.mul (cpw K c (D (0 :: t))) K.zero
    lib_ring
  | 1, t => by
    show K.mul (K.mul c c) K.zero = K.mul (cpw K c (D (1 :: t))) K.zero
    lib_ring
  | 2, t => by
    show K.mul (K.mul c c) K.zero = K.mul (cpw K c (D (2 :: t))) K.zero
    lib_ring
  | 3, t => by
    show K.mul (K.mul c c) (K.mul (cpw K c (dgd 0 + D t)) (f (0 :: t))) = K.mul (cpw K c (dgd 3 + D t)) (f (0 :: t))
    rw [cpw_add K c (D t) (dgd 3), cpw_add K c (D t) (dgd 0)]
    show K.mul (K.mul c c) (K.mul (K.mul K.one (cpw K c (D t))) (f (0 :: t)))
      = K.mul (K.mul (K.mul c (K.mul c K.one)) (cpw K c (D t))) (f (0 :: t))
    lib_ring
  | n + 4, t => by
    show K.mul (K.mul c c) K.zero = K.mul (cpw K c (D ((n + 4) :: t))) K.zero
    lib_ring

/-- the pullback of a shifted function: f(d :: −) pulled back is c^(deg d) times the pullback. -/
theorem mm_cons (c : R) (f : List Nat → R) (d : Nat) (u : List Nat) :
    mmF K c f (d :: u) = K.mul (cpw K c (dgd d)) (mmF K c (fun v => f (d :: v)) u) := by
  show K.mul (cpw K c (dgd d + D u)) (f (d :: u)) = K.mul (cpw K c (dgd d)) (K.mul (cpw K c (D u)) (f (d :: u)))
  rw [cpw_add K c (D u) (dgd d)]
  lib_ring

/-- **Λ [c]^* = c^2 [c]^* Λ.** -/
theorem lam_mm (c : R) : ∀ g (f : List Nat → R) s, Λg K g (mmF K c f) s = K.mul (K.mul c c) (mmF K c (Λg K g f) s)
  | 0, _, s => by
    show K.zero = K.mul (K.mul c c) (K.mul (cpw K c (D s)) K.zero)
    lib_ring
  | _ + 1, _, [] => by
    show K.zero = K.mul (K.mul c c) (K.mul (cpw K c (D [])) K.zero)
    lib_ring
  | g + 1, f, d :: t => by
    show K.add (aΛ K (mmF K c f) d t) (Λg K g (fun u => mmF K c f (d :: u)) t)
      = K.mul (K.mul c c) (K.mul (cpw K c (D (d :: t))) (K.add (aΛ K f d t) (Λg K g (fun u => f (d :: u)) t)))
    have e2 : Λg K g (fun u => mmF K c f (d :: u)) t
        = Λg K g (fun u => K.mul (cpw K c (dgd d)) (mmF K c (fun v => f (d :: v)) u)) t :=
      Λg_ext K g _ _ (fun u => mm_cons K c f d u) t
    have e3 : Λg K g (fun u => K.mul (cpw K c (dgd d)) (mmF K c (fun v => f (d :: v)) u)) t
        = K.mul (cpw K c (dgd d)) (Λg K g (mmF K c (fun v => f (d :: v))) t) :=
      Λg_smul K (cpw K c (dgd d)) g (mmF K c (fun v => f (d :: v))) t
    have e4 : Λg K g (mmF K c (fun v => f (d :: v))) t
        = K.mul (K.mul c c) (K.mul (cpw K c (D t)) (Λg K g (fun v => f (d :: v)) t)) :=
      lam_mm c g (fun v => f (d :: v)) t
    have q : cpw K c (D (d :: t)) = K.mul (cpw K c (dgd d)) (cpw K c (D t)) := cpw_add K c (D t) (dgd d)
    rw [aΛ_mm K c f d t, e2, e3, e4, q]
    lib_ring

/-- **c^2 L [c]^* = [c]^* L.** -/
theorem l_mm (c : R) : ∀ g (f : List Nat → R) s, K.mul (K.mul c c) (Lg K g (mmF K c f) s) = mmF K c (Lg K g f) s
  | 0, _, s => by
    show K.mul (K.mul c c) K.zero = K.mul (cpw K c (D s)) K.zero
    lib_ring
  | _ + 1, _, [] => by
    show K.mul (K.mul c c) K.zero = K.mul (cpw K c (D [])) K.zero
    lib_ring
  | g + 1, f, d :: t => by
    show K.mul (K.mul c c) (K.add (aL K (mmF K c f) d t) (Lg K g (fun u => mmF K c f (d :: u)) t))
      = K.mul (cpw K c (D (d :: t))) (K.add (aL K f d t) (Lg K g (fun u => f (d :: u)) t))
    have e2 : Lg K g (fun u => mmF K c f (d :: u)) t
        = Lg K g (fun u => K.mul (cpw K c (dgd d)) (mmF K c (fun v => f (d :: v)) u)) t :=
      Lg_ext K g _ _ (fun u => mm_cons K c f d u) t
    have e3 : Lg K g (fun u => K.mul (cpw K c (dgd d)) (mmF K c (fun v => f (d :: v)) u)) t
        = K.mul (cpw K c (dgd d)) (Lg K g (mmF K c (fun v => f (d :: v))) t) :=
      Lg_smul K (cpw K c (dgd d)) g (mmF K c (fun v => f (d :: v))) t
    have e4 : K.mul (K.mul c c) (Lg K g (mmF K c (fun v => f (d :: v))) t)
        = K.mul (cpw K c (D t)) (Lg K g (fun v => f (d :: v)) t) :=
      l_mm c g (fun v => f (d :: v)) t
    have e1 := aL_mm K c f d t
    have q : cpw K c (D (d :: t)) = K.mul (cpw K c (dgd d)) (cpw K c (D t)) := cpw_add K c (D t) (dgd d)
    have k1 : K.mul (K.mul c c) (K.add (aL K (mmF K c f) d t) (Lg K g (fun u => mmF K c f (d :: u)) t))
        = K.add (K.mul (K.mul c c) (aL K (mmF K c f) d t))
            (K.mul (cpw K c (dgd d)) (K.mul (K.mul c c) (Lg K g (mmF K c (fun v => f (d :: v))) t))) := by
      rw [e2, e3]
      lib_ring
    rw [k1, e1, e4, q]
    lib_ring

end

end SCBExtMmLam

#print axioms SCBExtMmLam.mmF
#print axioms SCBExtMmLam.aΛ_smul
#print axioms SCBExtMmLam.aL_smul
#print axioms SCBExtMmLam.Λg_smul
#print axioms SCBExtMmLam.Lg_smul
#print axioms SCBExtMmLam.aΛ_mm
#print axioms SCBExtMmLam.aL_mm
#print axioms SCBExtMmLam.mm_cons
#print axioms SCBExtMmLam.lam_mm
#print axioms SCBExtMmLam.l_mm
