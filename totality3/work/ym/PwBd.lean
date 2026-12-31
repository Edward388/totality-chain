/-
  ym/PwBd — T45, CL1-b3 (Band0, region of BandP, step 47m-15fq): **families bounded by a power of a number**.
    Pb e f    0 ≤ f d ≤ C e(d)^s for all d in the family, with C and s independent of d
    cst add mul pc le    constants, sums, products, fixed powers and smaller families
  BandP, Band0 and T45 stay open.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.LatPow

namespace PwBd

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec (of_cert)
open LinkIntegral (pwR)
open LinkNear (mn an sb)
open RatPow (o1)
open GridIt (mm)

theorem pw1 (e : Q) (h : ratO.le ratR.one e) : ∀ s, ratO.le ratR.one (pwR ratR e s)
  | 0 => ratO.le_refl _
  | s + 1 => by
    show ratO.le ratR.one (ratR.mul (pwR ratR e s) e)
    have a := mm _ _ _ _ o1 (ratO.le_trans _ _ _ o1 h) (pw1 e h s) h
    rw [ratR.one_mul] at a
    exact a

theorem pwa (e : Q) (s : Nat) : ∀ t, pwR ratR e (s + t) = ratR.mul (pwR ratR e s) (pwR ratR e t)
  | 0 => by
    show pwR ratR e s = ratR.mul (pwR ratR e s) ratR.one
    lib_ring
  | t + 1 => by
    show ratR.mul (pwR ratR e (s + t)) e = ratR.mul (pwR ratR e s) (ratR.mul (pwR ratR e t) e)
    rw [pwa e s t]
    lib_ring

variable {D : Type}

/-- **bounded by a power** -/
def Pb (H : D → Prop) (e f : D → Q) : Prop := ∃ (C : Q) (s : Nat), ratO.le ratR.zero C ∧ ∀ d, H d → ratO.le ratR.zero (f d) ∧ ratO.le (f d) (ratR.mul C (pwR ratR (e d) s))

variable (H : D → Prop) (e : D → Q) (he : ∀ d, H d → ratO.le ratR.one (e d))

include he in
theorem cst (c : Q) (c0 : ratO.le ratR.zero c) : Pb H e (fun _ => c) := ⟨c, 0, c0, fun d _ => ⟨c0, R2aAbs.leq ratR ratO _ _ (by
  show c = ratR.mul c ratR.one
  lib_ring)⟩⟩

include he in
theorem self : Pb H e e := ⟨ratR.one, 1, o1, fun d h => ⟨ratO.le_trans _ _ _ o1 (he d h), R2aAbs.leq ratR ratO _ _ (by
  show e d = ratR.mul ratR.one (ratR.mul ratR.one (e d))
  lib_ring)⟩⟩

theorem mul (f g : D → Q) (hf : Pb H e f) (hg : Pb H e g) : Pb H e (fun d => ratR.mul (f d) (g d)) := by
  obtain ⟨C, s, C0, h1⟩ := hf
  obtain ⟨C', s', C0', h2⟩ := hg
  refine ⟨ratR.mul C C', s + s', mn C0 C0', fun d h => ⟨mn (h1 d h).1 (h2 d h).1, ?_⟩⟩
  refine ratO.le_trans _ _ _ (mm _ _ _ _ (h1 d h).1 (ratO.le_trans _ _ _ (h2 d h).1 (h2 d h).2) (h1 d h).2 (h2 d h).2) (R2aAbs.leq ratR ratO _ _ ?_)
  rw [pwa]
  generalize pwR ratR (e d) s = x
  generalize pwR ratR (e d) s' = x'
  lib_ring

include he in
theorem add (f g : D → Q) (hf : Pb H e f) (hg : Pb H e g) : Pb H e (fun d => ratR.add (f d) (g d)) := by
  obtain ⟨C, s, C0, h1⟩ := hf
  obtain ⟨C', s', C0', h2⟩ := hg
  refine ⟨ratR.add C C', s + s', an C0 C0', fun d h => ⟨an (h1 d h).1 (h2 d h).1, ?_⟩⟩
  have p := pw1 (e d) (he d h) s
  have p' := pw1 (e d) (he d h) s'
  rw [pwa]
  show ratO.le (ratR.add (f d) (g d)) _
  refine of_cert ratR ratO _ _ _ (an (an (sb (h1 d h).2) (sb (h2 d h).2)) (an (mn (mn C0 (ratO.le_trans _ _ _ o1 p)) (sb p')) (mn (mn C0' (ratO.le_trans _ _ _ o1 p')) (sb p)))) ?_
  generalize pwR ratR (e d) s = x
  generalize pwR ratR (e d) s' = x'
  generalize f d = a
  generalize g d = b
  lib_ring

/-- a smaller family -/
theorem le (f g : D → Q) (hg : Pb H e g) (h : ∀ d, H d → ratO.le ratR.zero (f d) ∧ ratO.le (f d) (g d)) : Pb H e f := by
  obtain ⟨C, s, C0, h1⟩ := hg
  exact ⟨C, s, C0, fun d hd => ⟨(h d hd).1, ratO.le_trans _ _ _ (h d hd).2 (h1 d hd).2⟩⟩

include he in
/-- a fixed power -/
theorem pc (f : D → Q) (hf : Pb H e f) : ∀ n, Pb H e (fun d => PivGau.pc (f d) n)
  | 0 => cst H e he ratR.one o1
  | n + 1 => mul H e _ _ hf (pc f hf n)

include he in
/-- a fixed power, in the other form -/
theorem pw (f : D → Q) (hf : Pb H e f) : ∀ n, Pb H e (fun d => pwR ratR (f d) n)
  | 0 => cst H e he ratR.one o1
  | n + 1 => mul H e _ _ (pw f hf n) hf

end PwBd
#print axioms PwBd.pw1
#print axioms PwBd.pwa
#print axioms PwBd.cst
#print axioms PwBd.self
#print axioms PwBd.mul
#print axioms PwBd.add
#print axioms PwBd.le
#print axioms PwBd.pc
#print axioms PwBd.pw
