/-
  lang/UnitRoots — T49 (O3') (i'), tool: **a polynomial with n + 1 coefficients vanishing at n + 1 points whose
  pairwise differences are units is zero** — over any commutative ring (no field, no NoZD), e.g. ℤ/p^k at the
  Teichmüller roots z^c (differences z^a − z^b are units mod p). RootBound's synthetic division:
    Zeros, UDist, AllRoot   all coefficients 0; pairwise unit differences (later minus earlier); all r are roots
    zeros_div               divQ r acc t all 0 and divR r acc t = 0 ⇒ acc = 0 and t all 0
    roots_q                 f(r) = 0, s − r a unit, f(s) = 0 ⇒ (f / (x − r))(s) = 0
    unit_roots              |f| = n + 1, |rs| = n + 1, UDist rs, AllRoot f rs ⇒ Zeros f
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.RootBound
import lib.RingTac

namespace UnitRoots

open Frobenius RootBound YMChain

variable {R : Type} (K : DetChain.CRing R)

def Zeros : List R → Prop
  | [] => True
  | a :: t => a = K.zero ∧ Zeros t

def UDist : List R → Prop
  | [] => True
  | r :: rs => (∀ s, memL s rs → ∃ w, K.mul (K.add s (K.neg r)) w = K.one) ∧ UDist rs

def AllRoot (f : List R) : List R → Prop
  | [] => True
  | r :: rs => evH K r f = K.zero ∧ AllRoot f rs

theorem zeros_div (r : R) : ∀ (t : List R) (acc : R), Zeros K (divQ K r acc t) → divR K r acc t = K.zero →
    acc = K.zero ∧ Zeros K t
  | [], acc, _, h => ⟨h, trivial⟩
  | b :: t, acc, ⟨h0, hq⟩, h => by
    obtain ⟨h1, h2⟩ := zeros_div r t (K.add b (K.mul r acc)) hq h
    refine ⟨h0, ?_, h2⟩
    calc b = K.add (K.add b (K.mul r acc)) (K.neg (K.mul r acc)) := by lib_ring
      _ = K.add K.zero (K.neg (K.mul r K.zero)) := by rw [h1, h0]
      _ = K.zero := by lib_ring

theorem roots_q (r acc : R) (t : List R) (hr : evH K r (acc :: t) = K.zero) :
    ∀ rs : List R, (∀ s, memL s rs → ∃ w, K.mul (K.add s (K.neg r)) w = K.one) → AllRoot K (acc :: t) rs →
      AllRoot K (divQ K r acc t) rs
  | [], _, _ => trivial
  | s :: rs, hu, ⟨hs, hrs⟩ => by
    refine ⟨?_, roots_q r acc t hr rs (fun s' h' => hu s' (Or.inr h')) hrs⟩
    obtain ⟨w, hw⟩ := hu s (Or.inl rfl)
    have hd := div_identity K s r t acc
    rw [rem_root K r acc t, hr, hs] at hd
    calc evH K s (divQ K r acc t)
        = K.mul (K.mul (K.add s (K.neg r)) w) (evH K s (divQ K r acc t)) := by rw [hw]; lib_ring
      _ = K.mul w (K.add (K.mul (K.add s (K.neg r)) (evH K s (divQ K r acc t))) K.zero) := by lib_ring
      _ = K.mul w K.zero := by rw [← hd]
      _ = K.zero := by lib_ring

/-- **n + 1 roots with unit differences kill a polynomial with n + 1 coefficients**. -/
theorem unit_roots : ∀ (n : Nat) (acc : R) (t : List R), t.length = n → ∀ rs : List R, rs.length = n + 1 →
    UDist K rs → AllRoot K (acc :: t) rs → acc = K.zero ∧ Zeros K t
  | _, _, _, _, [], hl, _, _ => Nat.noConfusion hl
  | 0, acc, t, ht, r :: _, _, _, ha => by
    have hdr : divR K r acc t = K.zero := by rw [rem_root]; exact ha.1
    cases t with
    | nil => exact ⟨hdr, trivial⟩
    | cons b t' => exact Nat.noConfusion ht
  | n + 1, acc, t, ht, r :: rs, hl, hd, ha => by
    cases t with
    | nil => exact Nat.noConfusion ht
    | cons b t' =>
      have hdr : divR K r acc (b :: t') = K.zero := by rw [rem_root]; exact ha.1
      have hq := roots_q K r acc (b :: t') ha.1 rs hd.1 ha.2
      have ht'' : (divQ K r (K.add b (K.mul r acc)) t').length = n := by
        rw [len_divQ]; exact Nat.succ.inj ht
      obtain ⟨h1, h2⟩ := unit_roots n acc (divQ K r (K.add b (K.mul r acc)) t') ht'' rs (Nat.succ.inj hl) hd.2 hq
      exact zeros_div K r (b :: t') acc ⟨h1, h2⟩ hdr

end UnitRoots

#print axioms UnitRoots.zeros_div
#print axioms UnitRoots.roots_q
#print axioms UnitRoots.unit_roots
