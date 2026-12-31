/-
  lang/CechRefFun — LGL Shimura step, piece E3 (functoriality of refinement pullbacks on Čech cochains, the direct
  system behind Ȟ = colim over refinements). With transfers ω : F(U_u) → F(V_s), ω' : F(V_s) → F(W_t) and
  ω'' : F(U_u) → F(W_t) satisfying ω' s t ∘ ω u s = ω'' u t (transitivity of restriction):
      χ^* (φ^* c) = (φ ∘ χ)^* c                         (pb_comp, degrees 0 and 1: pb0_comp, pb1_comp)
      id^* c = c   when ω u u = id                       (pb1_id)
  and with lang/CechRefHom the induced maps on Ȟ^1 compose.
    pw0, pw1, pb0_comp, pb1_comp, pb0_id, pb1_id
  Lean 4 core plus lang/CechRefHom; proofs by hand, no axioms.
-/
import lang.CechRefHom

namespace CechRefFun

open DetChain LibRing CechCx CechRefHom

section
variable {R : Type}

/-- (φ^* c)_a through the transfer ω (degree 0). -/
def pw0 (ω : List Nat → List Nat → R → R) (φ : Nat → Nat) (c : Nat → R) (a : Nat) : R := ω [φ a] [a] (c (φ a))

/-- (φ^* c)_(a b) through the transfer ω (degree 1); the same as CechRefHom.pbw. -/
def pw1 (ω : List Nat → List Nat → R → R) (φ : Nat → Nat) (c : Nat → Nat → R) (a b : Nat) : R :=
  ω [φ a, φ b] [a, b] (c (φ a) (φ b))

/-- **χ^* φ^* = (φ ∘ χ)^* in degree 0.** -/
theorem pb0_comp (ω ω' ω'' : List Nat → List Nat → R → R) (φ χ : Nat → Nat)
    (htr : ∀ u s t x, ω' s t (ω u s x) = ω'' u t x) (c : Nat → R) (a : Nat) :
    pw0 ω' χ (pw0 ω φ c) a = pw0 ω'' (fun i => φ (χ i)) c a :=
  htr [φ (χ a)] [χ a] [a] (c (φ (χ a)))

/-- **χ^* φ^* = (φ ∘ χ)^* in degree 1.** -/
theorem pb1_comp (ω ω' ω'' : List Nat → List Nat → R → R) (φ χ : Nat → Nat)
    (htr : ∀ u s t x, ω' s t (ω u s x) = ω'' u t x) (c : Nat → Nat → R) (a b : Nat) :
    pw1 ω' χ (pw1 ω φ c) a b = pw1 ω'' (fun i => φ (χ i)) c a b :=
  htr [φ (χ a), φ (χ b)] [χ a, χ b] [a, b] (c (φ (χ a)) (φ (χ b)))

/-- **the identity refinement acts as the identity (degree 0).** -/
theorem pb0_id (ω : List Nat → List Nat → R → R) (hid : ∀ u x, ω u u x = x) (c : Nat → R) (a : Nat) :
    pw0 ω (fun i => i) c a = c a :=
  hid [a] (c a)

/-- **the identity refinement acts as the identity (degree 1).** -/
theorem pb1_id (ω : List Nat → List Nat → R → R) (hid : ∀ u x, ω u u x = x) (c : Nat → Nat → R) (a b : Nat) :
    pw1 ω (fun i => i) c a b = c a b :=
  hid [a, b] (c a b)

end

end CechRefFun

#print axioms CechRefFun.pw0
#print axioms CechRefFun.pw1
#print axioms CechRefFun.pb0_comp
#print axioms CechRefFun.pb1_comp
#print axioms CechRefFun.pb0_id
#print axioms CechRefFun.pb1_id
