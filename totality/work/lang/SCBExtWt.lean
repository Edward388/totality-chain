/-
  lang/SCBExtWt — SC_MAP step S11-B6 / S4g route G5: the rest of the sl2 triple on the exterior algebra
  Λ^*(Q^(2g)) of lang/SCBExtSl2. With H = degree − g (Hg),
      H (L f) − L (H f) = 2 L f,      H (Λ f) − Λ (H f) = −2 Λ f                              (ext_hL, ext_hΛ)
  so (L, H, Λ) is an sl2 triple together with lang/SCBExtSl2.ext_comm: the cohomology of an abelian variety (and
  each fibre of the Kahler identities) is an sl2 representation for the cup product with ω = Σ x_i ∧ y_i.
    aL_cmul, aΛ_cmul, Lg_cmul, Λg_cmul, loc_hL, loc_hΛ, ext_hL, ext_hΛ
  Lean 4 core plus lang/SCBExtSl2; proofs by hand (lib_ring), no axioms.
-/
import lang.SCBExtSl2

namespace SCBExtWt

open DetChain LibRing SCBExtSl2

section
variable {R : Type} (K : CRing R)

theorem aL_cmul (c : R) (f : List Nat → R) : ∀ d t, aL K (fun s => K.mul c (f s)) d t = K.mul c (aL K f d t)
  | 0, _ => by
    show K.zero = K.mul c K.zero
    lib_ring
  | 1, _ => by
    show K.zero = K.mul c K.zero
    lib_ring
  | 2, _ => by
    show K.zero = K.mul c K.zero
    lib_ring
  | 3, _ => rfl
  | _ + 4, _ => by
    show K.zero = K.mul c K.zero
    lib_ring

theorem aΛ_cmul (c : R) (f : List Nat → R) : ∀ d t, aΛ K (fun s => K.mul c (f s)) d t = K.mul c (aΛ K f d t)
  | 0, _ => rfl
  | 1, _ => by
    show K.zero = K.mul c K.zero
    lib_ring
  | 2, _ => by
    show K.zero = K.mul c K.zero
    lib_ring
  | 3, _ => by
    show K.zero = K.mul c K.zero
    lib_ring
  | _ + 4, _ => by
    show K.zero = K.mul c K.zero
    lib_ring

theorem Lg_cmul (c : R) : ∀ g (f : List Nat → R) s, Lg K g (fun s => K.mul c (f s)) s = K.mul c (Lg K g f s)
  | 0, _, _ => by
    show K.zero = K.mul c K.zero
    lib_ring
  | _ + 1, _, [] => by
    show K.zero = K.mul c K.zero
    lib_ring
  | g + 1, f, d :: t => by
    show K.add (aL K (fun s => K.mul c (f s)) d t) (Lg K g (fun u => K.mul c (f (d :: u))) t)
      = K.mul c (K.add (aL K f d t) (Lg K g (fun u => f (d :: u)) t))
    rw [aL_cmul K c f d t, Lg_cmul c g (fun u => f (d :: u)) t]
    lib_ring

theorem Λg_cmul (c : R) : ∀ g (f : List Nat → R) s, Λg K g (fun s => K.mul c (f s)) s = K.mul c (Λg K g f s)
  | 0, _, _ => by
    show K.zero = K.mul c K.zero
    lib_ring
  | _ + 1, _, [] => by
    show K.zero = K.mul c K.zero
    lib_ring
  | g + 1, f, d :: t => by
    show K.add (aΛ K (fun s => K.mul c (f s)) d t) (Λg K g (fun u => K.mul c (f (d :: u))) t)
      = K.mul c (K.add (aΛ K f d t) (Λg K g (fun u => f (d :: u)) t))
    rw [aΛ_cmul K c f d t, Λg_cmul c g (fun u => f (d :: u)) t]
    lib_ring

/-- the head digit: [h, L] = 2 L on one factor. -/
theorem loc_hL (g : Nat) (f : List Nat → R) : ∀ d t,
    K.add (K.mul (K.add (hw K d) (Hg K g t)) (aL K f d t)) (K.neg (aL K (fun s => K.mul (Hg K (g + 1) s) (f s)) d t))
    = K.mul (K.add K.one K.one) (aL K f d t)
  | 0, t => by
    show K.add (K.mul (K.add (K.neg K.one) (Hg K g t)) K.zero) (K.neg K.zero)
      = K.mul (K.add K.one K.one) K.zero
    lib_ring
  | 1, t => by
    show K.add (K.mul (K.add K.zero (Hg K g t)) K.zero) (K.neg K.zero)
      = K.mul (K.add K.one K.one) K.zero
    lib_ring
  | 2, t => by
    show K.add (K.mul (K.add K.zero (Hg K g t)) K.zero) (K.neg K.zero)
      = K.mul (K.add K.one K.one) K.zero
    lib_ring
  | 3, t => by
    show K.add (K.mul (K.add K.one (Hg K g t)) (f (0 :: t)))
        (K.neg (K.mul (K.add (K.neg K.one) (Hg K g t)) (f (0 :: t))))
      = K.mul (K.add K.one K.one) (f (0 :: t))
    lib_ring
  | n + 4, t => by
    show K.add (K.mul (K.add K.zero (Hg K g t)) K.zero) (K.neg K.zero)
      = K.mul (K.add K.one K.one) K.zero
    lib_ring

/-- the head digit: [h, Λ] = −2 Λ on one factor. -/
theorem loc_hΛ (g : Nat) (f : List Nat → R) : ∀ d t,
    K.add (K.mul (K.add (hw K d) (Hg K g t)) (aΛ K f d t)) (K.neg (aΛ K (fun s => K.mul (Hg K (g + 1) s) (f s)) d t))
    = K.neg (K.mul (K.add K.one K.one) (aΛ K f d t))
  | 0, t => by
    show K.add (K.mul (K.add (K.neg K.one) (Hg K g t)) (f (3 :: t)))
        (K.neg (K.mul (K.add K.one (Hg K g t)) (f (3 :: t))))
      = K.neg (K.mul (K.add K.one K.one) (f (3 :: t)))
    lib_ring
  | 1, t => by
    show K.add (K.mul (K.add K.zero (Hg K g t)) K.zero) (K.neg K.zero)
      = K.neg (K.mul (K.add K.one K.one) K.zero)
    lib_ring
  | 2, t => by
    show K.add (K.mul (K.add K.zero (Hg K g t)) K.zero) (K.neg K.zero)
      = K.neg (K.mul (K.add K.one K.one) K.zero)
    lib_ring
  | 3, t => by
    show K.add (K.mul (K.add K.one (Hg K g t)) K.zero) (K.neg K.zero)
      = K.neg (K.mul (K.add K.one K.one) K.zero)
    lib_ring
  | n + 4, t => by
    show K.add (K.mul (K.add K.zero (Hg K g t)) K.zero) (K.neg K.zero)
      = K.neg (K.mul (K.add K.one K.one) K.zero)
    lib_ring

/-- **[H, L] = 2 L on the exterior algebra.** -/
theorem ext_hL : ∀ g (f : List Nat → R) s,
    K.add (K.mul (Hg K g s) (Lg K g f s)) (K.neg (Lg K g (fun u => K.mul (Hg K g u) (f u)) s))
    = K.mul (K.add K.one K.one) (Lg K g f s)
  | 0, _, _ => by
    show K.add (K.mul K.zero K.zero) (K.neg K.zero) = K.mul (K.add K.one K.one) K.zero
    lib_ring
  | _ + 1, _, [] => by
    show K.add (K.mul K.zero K.zero) (K.neg K.zero) = K.mul (K.add K.one K.one) K.zero
    lib_ring
  | g + 1, f, d :: t => by
    have e1 : Lg K g (fun u => K.mul (Hg K (g + 1) (d :: u)) (f (d :: u))) t
        = K.add (K.mul (hw K d) (Lg K g (fun u => f (d :: u)) t)) (Lg K g (fun u => K.mul (Hg K g u) (f (d :: u))) t) :=
      (Lg_ext K g (fun u => K.mul (Hg K (g + 1) (d :: u)) (f (d :: u)))
        (fun u => K.add (K.mul (hw K d) (f (d :: u))) (K.mul (Hg K g u) (f (d :: u))))
        (fun u => by
          show K.mul (K.add (hw K d) (Hg K g u)) (f (d :: u)) = K.add (K.mul (hw K d) (f (d :: u))) (K.mul (Hg K g u) (f (d :: u)))
          lib_ring) t).trans
      ((Lg_add K g (fun u => K.mul (hw K d) (f (d :: u))) (fun u => K.mul (Hg K g u) (f (d :: u))) t).trans
        (by rw [Lg_cmul K (hw K d) g (fun u => f (d :: u)) t]))
    have ih := ext_hL g (fun u => f (d :: u)) t
    have key := loc_hL K g f d t
    show K.add (K.mul (K.add (hw K d) (Hg K g t)) (K.add (aL K f d t) (Lg K g (fun u => f (d :: u)) t)))
        (K.neg (K.add (aL K (fun s => K.mul (Hg K (g + 1) s) (f s)) d t)
          (Lg K g (fun u => K.mul (Hg K (g + 1) (d :: u)) (f (d :: u))) t)))
      = K.mul (K.add K.one K.one) (K.add (aL K f d t) (Lg K g (fun u => f (d :: u)) t))
    rw [e1]
    calc _ = K.add (K.add (K.mul (K.add (hw K d) (Hg K g t)) (aL K f d t))
            (K.neg (aL K (fun s => K.mul (Hg K (g + 1) s) (f s)) d t)))
          (K.add (K.mul (Hg K g t) (Lg K g (fun u => f (d :: u)) t))
            (K.neg (Lg K g (fun u => K.mul (Hg K g u) (f (d :: u))) t))) := by lib_ring
      _ = K.add (K.mul (K.add K.one K.one) (aL K f d t))
          (K.mul (K.add K.one K.one) (Lg K g (fun u => f (d :: u)) t)) := by rw [key, ih]
      _ = _ := by lib_ring

/-- **[H, Λ] = −2 Λ on the exterior algebra.** -/
theorem ext_hΛ : ∀ g (f : List Nat → R) s,
    K.add (K.mul (Hg K g s) (Λg K g f s)) (K.neg (Λg K g (fun u => K.mul (Hg K g u) (f u)) s))
    = K.neg (K.mul (K.add K.one K.one) (Λg K g f s))
  | 0, _, _ => by
    show K.add (K.mul K.zero K.zero) (K.neg K.zero) = K.neg (K.mul (K.add K.one K.one) K.zero)
    lib_ring
  | _ + 1, _, [] => by
    show K.add (K.mul K.zero K.zero) (K.neg K.zero) = K.neg (K.mul (K.add K.one K.one) K.zero)
    lib_ring
  | g + 1, f, d :: t => by
    have e1 : Λg K g (fun u => K.mul (Hg K (g + 1) (d :: u)) (f (d :: u))) t
        = K.add (K.mul (hw K d) (Λg K g (fun u => f (d :: u)) t)) (Λg K g (fun u => K.mul (Hg K g u) (f (d :: u))) t) :=
      (Λg_ext K g (fun u => K.mul (Hg K (g + 1) (d :: u)) (f (d :: u)))
        (fun u => K.add (K.mul (hw K d) (f (d :: u))) (K.mul (Hg K g u) (f (d :: u))))
        (fun u => by
          show K.mul (K.add (hw K d) (Hg K g u)) (f (d :: u)) = K.add (K.mul (hw K d) (f (d :: u))) (K.mul (Hg K g u) (f (d :: u)))
          lib_ring) t).trans
      ((Λg_add K g (fun u => K.mul (hw K d) (f (d :: u))) (fun u => K.mul (Hg K g u) (f (d :: u))) t).trans
        (by rw [Λg_cmul K (hw K d) g (fun u => f (d :: u)) t]))
    have ih := ext_hΛ g (fun u => f (d :: u)) t
    have key := loc_hΛ K g f d t
    show K.add (K.mul (K.add (hw K d) (Hg K g t)) (K.add (aΛ K f d t) (Λg K g (fun u => f (d :: u)) t)))
        (K.neg (K.add (aΛ K (fun s => K.mul (Hg K (g + 1) s) (f s)) d t)
          (Λg K g (fun u => K.mul (Hg K (g + 1) (d :: u)) (f (d :: u))) t)))
      = K.neg (K.mul (K.add K.one K.one) (K.add (aΛ K f d t) (Λg K g (fun u => f (d :: u)) t)))
    rw [e1]
    calc _ = K.add (K.add (K.mul (K.add (hw K d) (Hg K g t)) (aΛ K f d t))
            (K.neg (aΛ K (fun s => K.mul (Hg K (g + 1) s) (f s)) d t)))
          (K.add (K.mul (Hg K g t) (Λg K g (fun u => f (d :: u)) t))
            (K.neg (Λg K g (fun u => K.mul (Hg K g u) (f (d :: u))) t))) := by lib_ring
      _ = K.add (K.neg (K.mul (K.add K.one K.one) (aΛ K f d t)))
          (K.neg (K.mul (K.add K.one K.one) (Λg K g (fun u => f (d :: u)) t))) := by rw [key, ih]
      _ = _ := by lib_ring

end

end SCBExtWt

#print axioms SCBExtWt.aL_cmul
#print axioms SCBExtWt.aΛ_cmul
#print axioms SCBExtWt.Lg_cmul
#print axioms SCBExtWt.Λg_cmul
#print axioms SCBExtWt.loc_hL
#print axioms SCBExtWt.loc_hΛ
#print axioms SCBExtWt.ext_hL
#print axioms SCBExtWt.ext_hΛ
