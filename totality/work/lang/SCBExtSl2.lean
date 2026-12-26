/-
  lang/SCBExtSl2 — SC_MAP step S4g, routes G5 and G1 (first Lean statement): the Lefschetz sl2 relation on the
  exterior algebra of a symplectic vector space, the pointwise Kahler identity and the cohomology of an abelian variety.
  Λ^*(Q^(2g)) with basis x_1, y_1, …, x_g, y_g and ω = Σ x_i ∧ y_i is the tensor product of g copies of
  Λ^*(Q^2) = span(1, x, y, x ∧ y) (no signs, since ω is even); a basis vector is a list of digits, 0 = 1, 1 = x,
  2 = y, 3 = x ∧ y. L = ω ∧ − sends digit 0 to 3 in one place, Λ (contraction with ω) sends 3 to 0:
      (L f)(d :: t) = [d = 3] f(0 :: t) + L(f(d :: −))(t),   (Λ f)(d :: t) = [d = 0] f(3 :: t) + Λ(f(d :: −))(t).
  Then on coefficient functions
      L(Λ f) − Λ(L f) = H · f,   H(d_1 … d_g) = Σ_j h(d_j),  h(0) = −1, h(1) = h(2) = 0, h(3) = 1        (ext_comm)
  i.e. [L, Λ] = (degree − g): the sl2 relation that lang/SCBInjSl2 and lang/SCBSurjSl2 turn into hard Lefschetz.
  The one-factor case is local_comm; the step to g + 1 factors is the sum rule of lang/SCBProd, done pointwise.
    aL, aΛ, hw, Lg, Λg, Hg, aL_ext, aΛ_ext, Lg_ext, Λg_ext, aL_add, aΛ_add, Lg_add, Λg_add, Lg_zero, Λg_zero,
    aL_zero, aΛ_zero, local_comm, ext_comm
  Lean 4 core plus lang/FrobTrace2 (for lib_ring); proofs by hand, no axioms.
-/
import lang.FrobTrace2

namespace SCBExtSl2

open DetChain LibRing

section
variable {R : Type} (K : CRing R)

/-- the L-part of one factor: digit 3 comes from digit 0. -/
def aL (f : List Nat → R) : Nat → List Nat → R
  | 0, _ => K.zero
  | 1, _ => K.zero
  | 2, _ => K.zero
  | 3, t => f (0 :: t)
  | _ + 4, _ => K.zero

/-- the Λ-part of one factor: digit 0 comes from digit 3. -/
def aΛ (f : List Nat → R) : Nat → List Nat → R
  | 0, t => f (3 :: t)
  | 1, _ => K.zero
  | 2, _ => K.zero
  | 3, _ => K.zero
  | _ + 4, _ => K.zero

/-- the weight of a digit minus one. -/
def hw : Nat → R
  | 0 => K.neg K.one
  | 1 => K.zero
  | 2 => K.zero
  | 3 => K.one
  | _ + 4 => K.zero

/-- L on g factors. -/
def Lg : Nat → (List Nat → R) → List Nat → R
  | 0, _, _ => K.zero
  | _ + 1, _, [] => K.zero
  | g + 1, f, d :: t => K.add (aL K f d t) (Lg g (fun u => f (d :: u)) t)

/-- Λ on g factors. -/
def Λg : Nat → (List Nat → R) → List Nat → R
  | 0, _, _ => K.zero
  | _ + 1, _, [] => K.zero
  | g + 1, f, d :: t => K.add (aΛ K f d t) (Λg g (fun u => f (d :: u)) t)

/-- the weight operator (degree − g) on g factors. -/
def Hg : Nat → List Nat → R
  | 0, _ => K.zero
  | _ + 1, [] => K.zero
  | g + 1, d :: t => K.add (hw K d) (Hg g t)

theorem aL_ext (f f' : List Nat → R) (h : ∀ s, f s = f' s) : ∀ d t, aL K f d t = aL K f' d t
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, t => h (0 :: t)
  | _ + 4, _ => rfl

theorem aΛ_ext (f f' : List Nat → R) (h : ∀ s, f s = f' s) : ∀ d t, aΛ K f d t = aΛ K f' d t
  | 0, t => h (3 :: t)
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | _ + 4, _ => rfl

theorem Lg_ext : ∀ g (f f' : List Nat → R), (∀ s, f s = f' s) → ∀ s, Lg K g f s = Lg K g f' s
  | 0, _, _, _, _ => rfl
  | _ + 1, _, _, _, [] => rfl
  | g + 1, f, f', h, d :: t => by
    show K.add (aL K f d t) (Lg K g (fun u => f (d :: u)) t) = K.add (aL K f' d t) (Lg K g (fun u => f' (d :: u)) t)
    rw [aL_ext K f f' h d t, Lg_ext g (fun u => f (d :: u)) (fun u => f' (d :: u)) (fun u => h (d :: u)) t]

theorem Λg_ext : ∀ g (f f' : List Nat → R), (∀ s, f s = f' s) → ∀ s, Λg K g f s = Λg K g f' s
  | 0, _, _, _, _ => rfl
  | _ + 1, _, _, _, [] => rfl
  | g + 1, f, f', h, d :: t => by
    show K.add (aΛ K f d t) (Λg K g (fun u => f (d :: u)) t) = K.add (aΛ K f' d t) (Λg K g (fun u => f' (d :: u)) t)
    rw [aΛ_ext K f f' h d t, Λg_ext g (fun u => f (d :: u)) (fun u => f' (d :: u)) (fun u => h (d :: u)) t]

theorem aL_add (f1 f2 : List Nat → R) : ∀ d t,
    aL K (fun s => K.add (f1 s) (f2 s)) d t = K.add (aL K f1 d t) (aL K f2 d t)
  | 0, _ => by
    show K.zero = K.add K.zero K.zero
    lib_ring
  | 1, _ => by
    show K.zero = K.add K.zero K.zero
    lib_ring
  | 2, _ => by
    show K.zero = K.add K.zero K.zero
    lib_ring
  | 3, _ => rfl
  | _ + 4, _ => by
    show K.zero = K.add K.zero K.zero
    lib_ring

theorem aΛ_add (f1 f2 : List Nat → R) : ∀ d t,
    aΛ K (fun s => K.add (f1 s) (f2 s)) d t = K.add (aΛ K f1 d t) (aΛ K f2 d t)
  | 0, _ => rfl
  | 1, _ => by
    show K.zero = K.add K.zero K.zero
    lib_ring
  | 2, _ => by
    show K.zero = K.add K.zero K.zero
    lib_ring
  | 3, _ => by
    show K.zero = K.add K.zero K.zero
    lib_ring
  | _ + 4, _ => by
    show K.zero = K.add K.zero K.zero
    lib_ring

theorem Lg_add : ∀ g (f1 f2 : List Nat → R) s,
    Lg K g (fun s => K.add (f1 s) (f2 s)) s = K.add (Lg K g f1 s) (Lg K g f2 s)
  | 0, _, _, _ => by
    show K.zero = K.add K.zero K.zero
    lib_ring
  | _ + 1, _, _, [] => by
    show K.zero = K.add K.zero K.zero
    lib_ring
  | g + 1, f1, f2, d :: t => by
    show K.add (aL K (fun s => K.add (f1 s) (f2 s)) d t) (Lg K g (fun u => K.add (f1 (d :: u)) (f2 (d :: u))) t)
      = K.add (K.add (aL K f1 d t) (Lg K g (fun u => f1 (d :: u)) t)) (K.add (aL K f2 d t) (Lg K g (fun u => f2 (d :: u)) t))
    rw [aL_add K f1 f2 d t, Lg_add g (fun u => f1 (d :: u)) (fun u => f2 (d :: u)) t]
    lib_ring

theorem Λg_add : ∀ g (f1 f2 : List Nat → R) s,
    Λg K g (fun s => K.add (f1 s) (f2 s)) s = K.add (Λg K g f1 s) (Λg K g f2 s)
  | 0, _, _, _ => by
    show K.zero = K.add K.zero K.zero
    lib_ring
  | _ + 1, _, _, [] => by
    show K.zero = K.add K.zero K.zero
    lib_ring
  | g + 1, f1, f2, d :: t => by
    show K.add (aΛ K (fun s => K.add (f1 s) (f2 s)) d t) (Λg K g (fun u => K.add (f1 (d :: u)) (f2 (d :: u))) t)
      = K.add (K.add (aΛ K f1 d t) (Λg K g (fun u => f1 (d :: u)) t)) (K.add (aΛ K f2 d t) (Λg K g (fun u => f2 (d :: u)) t))
    rw [aΛ_add K f1 f2 d t, Λg_add g (fun u => f1 (d :: u)) (fun u => f2 (d :: u)) t]
    lib_ring

theorem aL_zero : ∀ d t, aL K (fun _ => K.zero) d t = K.zero
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | _ + 4, _ => rfl

theorem aΛ_zero : ∀ d t, aΛ K (fun _ => K.zero) d t = K.zero
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | _ + 4, _ => rfl

theorem Lg_zero : ∀ g s, Lg K g (fun _ => K.zero) s = K.zero
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | g + 1, d :: t => by
    show K.add (aL K (fun _ => K.zero) d t) (Lg K g (fun _ => K.zero) t) = K.zero
    rw [aL_zero K d t, Lg_zero g t]
    lib_ring

theorem Λg_zero : ∀ g s, Λg K g (fun _ => K.zero) s = K.zero
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | g + 1, d :: t => by
    show K.add (aΛ K (fun _ => K.zero) d t) (Λg K g (fun _ => K.zero) t) = K.zero
    rw [aΛ_zero K d t, Λg_zero g t]
    lib_ring

/-- **one factor: the new terms of [L, Λ] at the head digit are h(d) f.** -/
theorem local_comm (g : Nat) (f : List Nat → R) : ∀ d t,
    K.add (K.add (aL K (Λg K (g + 1) f) d t) (Lg K g (fun u => aΛ K f d u) t))
      (K.neg (K.add (aΛ K (Lg K (g + 1) f) d t) (Λg K g (fun u => aL K f d u) t)))
    = K.mul (hw K d) (f (d :: t))
  | 0, t => by
    have z : Λg K g (fun u => aL K f 0 u) t = K.zero :=
      (Λg_ext K g (fun u => aL K f 0 u) (fun _ => K.zero) (fun _ => rfl) t).trans (Λg_zero K g t)
    rw [z]
    show K.add (K.add K.zero (Lg K g (fun u => f (3 :: u)) t))
        (K.neg (K.add (K.add (f (0 :: t)) (Lg K g (fun u => f (3 :: u)) t)) K.zero))
      = K.mul (K.neg K.one) (f (0 :: t))
    lib_ring
  | 1, t => by
    have z1 : Lg K g (fun u => aΛ K f 1 u) t = K.zero :=
      (Lg_ext K g (fun u => aΛ K f 1 u) (fun _ => K.zero) (fun _ => rfl) t).trans (Lg_zero K g t)
    have z2 : Λg K g (fun u => aL K f 1 u) t = K.zero :=
      (Λg_ext K g (fun u => aL K f 1 u) (fun _ => K.zero) (fun _ => rfl) t).trans (Λg_zero K g t)
    rw [z1, z2]
    show K.add (K.add K.zero K.zero) (K.neg (K.add K.zero K.zero)) = K.mul K.zero (f (1 :: t))
    lib_ring
  | 2, t => by
    have z1 : Lg K g (fun u => aΛ K f 2 u) t = K.zero :=
      (Lg_ext K g (fun u => aΛ K f 2 u) (fun _ => K.zero) (fun _ => rfl) t).trans (Lg_zero K g t)
    have z2 : Λg K g (fun u => aL K f 2 u) t = K.zero :=
      (Λg_ext K g (fun u => aL K f 2 u) (fun _ => K.zero) (fun _ => rfl) t).trans (Λg_zero K g t)
    rw [z1, z2]
    show K.add (K.add K.zero K.zero) (K.neg (K.add K.zero K.zero)) = K.mul K.zero (f (2 :: t))
    lib_ring
  | 3, t => by
    have z1 : Lg K g (fun u => aΛ K f 3 u) t = K.zero :=
      (Lg_ext K g (fun u => aΛ K f 3 u) (fun _ => K.zero) (fun _ => rfl) t).trans (Lg_zero K g t)
    have z2 : Λg K g (fun u => aL K f 3 u) t = Λg K g (fun u => f (0 :: u)) t :=
      Λg_ext K g (fun u => aL K f 3 u) (fun u => f (0 :: u)) (fun _ => rfl) t
    rw [z1, z2]
    show K.add (K.add (K.add (f (3 :: t)) (Λg K g (fun u => f (0 :: u)) t)) K.zero)
        (K.neg (K.add K.zero (Λg K g (fun u => f (0 :: u)) t)))
      = K.mul K.one (f (3 :: t))
    lib_ring
  | n + 4, t => by
    have z1 : Lg K g (fun u => aΛ K f (n + 4) u) t = K.zero :=
      (Lg_ext K g (fun u => aΛ K f (n + 4) u) (fun _ => K.zero) (fun _ => rfl) t).trans (Lg_zero K g t)
    have z2 : Λg K g (fun u => aL K f (n + 4) u) t = K.zero :=
      (Λg_ext K g (fun u => aL K f (n + 4) u) (fun _ => K.zero) (fun _ => rfl) t).trans (Λg_zero K g t)
    rw [z1, z2]
    show K.add (K.add K.zero K.zero) (K.neg (K.add K.zero K.zero)) = K.mul K.zero (f ((n + 4) :: t))
    lib_ring

/-- **[L, Λ] = H on the exterior algebra of a symplectic space: L(Λ f) − Λ(L f) = (degree − g) f.** -/
theorem ext_comm : ∀ g (f : List Nat → R) s,
    K.add (Lg K g (Λg K g f) s) (K.neg (Λg K g (Lg K g f) s)) = K.mul (Hg K g s) (f s)
  | 0, f, s => by
    show K.add K.zero (K.neg K.zero) = K.mul K.zero (f s)
    lib_ring
  | _ + 1, _, [] => by
    show K.add K.zero (K.neg K.zero) = K.mul K.zero _
    lib_ring
  | g + 1, f, d :: t => by
    have e1 : Lg K g (fun u => Λg K (g + 1) f (d :: u)) t
        = K.add (Lg K g (fun u => aΛ K f d u) t) (Lg K g (Λg K g (fun u => f (d :: u))) t) :=
      (Lg_ext K g (fun u => Λg K (g + 1) f (d :: u))
        (fun u => K.add (aΛ K f d u) (Λg K g (fun u' => f (d :: u')) u)) (fun _ => rfl) t).trans
        (Lg_add K g (fun u => aΛ K f d u) (Λg K g (fun u' => f (d :: u'))) t)
    have e2 : Λg K g (fun u => Lg K (g + 1) f (d :: u)) t
        = K.add (Λg K g (fun u => aL K f d u) t) (Λg K g (Lg K g (fun u => f (d :: u))) t) :=
      (Λg_ext K g (fun u => Lg K (g + 1) f (d :: u))
        (fun u => K.add (aL K f d u) (Lg K g (fun u' => f (d :: u')) u)) (fun _ => rfl) t).trans
        (Λg_add K g (fun u => aL K f d u) (Lg K g (fun u' => f (d :: u'))) t)
    have ih := ext_comm g (fun u => f (d :: u)) t
    have key := local_comm K g f d t
    show K.add (K.add (aL K (Λg K (g + 1) f) d t) (Lg K g (fun u => Λg K (g + 1) f (d :: u)) t))
        (K.neg (K.add (aΛ K (Lg K (g + 1) f) d t) (Λg K g (fun u => Lg K (g + 1) f (d :: u)) t)))
      = K.mul (K.add (hw K d) (Hg K g t)) (f (d :: t))
    rw [e1, e2]
    calc _ = K.add (K.add (K.add (aL K (Λg K (g + 1) f) d t) (Lg K g (fun u => aΛ K f d u) t))
            (K.neg (K.add (aΛ K (Lg K (g + 1) f) d t) (Λg K g (fun u => aL K f d u) t))))
          (K.add (Lg K g (Λg K g (fun u => f (d :: u))) t) (K.neg (Λg K g (Lg K g (fun u => f (d :: u))) t))) := by
          lib_ring
      _ = K.add (K.mul (hw K d) (f (d :: t))) (K.mul (Hg K g t) (f (d :: t))) := by rw [key, ih]
      _ = K.mul (K.add (hw K d) (Hg K g t)) (f (d :: t)) := by lib_ring

end

end SCBExtSl2

#print axioms SCBExtSl2.aL
#print axioms SCBExtSl2.aΛ
#print axioms SCBExtSl2.hw
#print axioms SCBExtSl2.Lg
#print axioms SCBExtSl2.Λg
#print axioms SCBExtSl2.Hg
#print axioms SCBExtSl2.aL_ext
#print axioms SCBExtSl2.aΛ_ext
#print axioms SCBExtSl2.Lg_ext
#print axioms SCBExtSl2.Λg_ext
#print axioms SCBExtSl2.aL_add
#print axioms SCBExtSl2.aΛ_add
#print axioms SCBExtSl2.Lg_add
#print axioms SCBExtSl2.Λg_add
#print axioms SCBExtSl2.aL_zero
#print axioms SCBExtSl2.aΛ_zero
#print axioms SCBExtSl2.Lg_zero
#print axioms SCBExtSl2.Λg_zero
#print axioms SCBExtSl2.local_comm
#print axioms SCBExtSl2.ext_comm
