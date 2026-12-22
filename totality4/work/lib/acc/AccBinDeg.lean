/-
  lib/acc/AccBinDeg.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), 5' round 194 (wall W34a, the
  upper side): the binomial-degree calculus for functions of a count c. Dg d f says that f : Nat → Nat has
  forward differences down to a constant after d steps (all differences natural numbers). The class is closed
  under constants, sums, shifts and products (degrees add: dg_mul), contains c ↦ C(c, u) at degree u (dg_ch), and
  every member is a natural combination of binomials (newton: f c = Σ_{u ≤ d} q u · C(c, u)); so a function of
  binomial degree d of the number of true inputs is a symmetric polynomial of degree d in the inputs.
    Dg, ch_zero, dg_congr, dg_const, dg_mono, dg_add, dg_smul, dg_shift, dg_mul_succ, dg_mul, dg_ch, bs, bs_zero, bs_step, newton
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccMod6Sym

namespace LibAccBinDeg
open LibAccMod6Sym

/-- binomial degree at most d. -/
def Dg : Nat → (Nat → Nat) → Prop
  | 0, f => ∀ c, f c = f 0
  | d + 1, f => ∃ g : Nat → Nat, Dg d g ∧ ∀ c, f (c + 1) = f c + g c

theorem dg_congr : ∀ (d : Nat) (f f' : Nat → Nat), (∀ c, f c = f' c) → Dg d f → Dg d f'
  | 0, f, f', e, h => fun c => by rw [← e c, ← e 0]; exact h c
  | d + 1, f, f', e, h => by
    obtain ⟨g, hg, hs⟩ := h
    exact ⟨g, hg, fun c => by rw [← e (c + 1), ← e c]; exact hs c⟩

theorem dg_const (k : Nat) : ∀ d, Dg d (fun _ => k)
  | 0 => fun _ => rfl
  | d + 1 => ⟨fun _ => 0, dg_const 0 d, fun _ => rfl⟩

theorem dg_mono : ∀ (d : Nat) (f : Nat → Nat), Dg d f → Dg (d + 1) f
  | 0, f, h => ⟨fun _ => 0, fun _ => rfl, fun c => by
      show f (c + 1) = f c + 0
      rw [h (c + 1), h c]; rfl⟩
  | d + 1, _, h => by
    obtain ⟨g, hg, hs⟩ := h
    exact ⟨g, dg_mono d g hg, hs⟩

theorem dg_add : ∀ (d : Nat) (f h : Nat → Nat), Dg d f → Dg d h → Dg d (fun c => f c + h c)
  | 0, f, h, hf, hh => fun c => by
    show f c + h c = f 0 + h 0
    rw [hf c, hh c]
  | d + 1, f, h, hf, hh => by
    obtain ⟨g1, hg1, hs1⟩ := hf
    obtain ⟨g2, hg2, hs2⟩ := hh
    refine ⟨fun c => g1 c + g2 c, dg_add d g1 g2 hg1 hg2, fun c => ?_⟩
    show f (c + 1) + h (c + 1) = f c + h c + (g1 c + g2 c)
    rw [hs1 c, hs2 c]
    exact (show f c + g1 c + (h c + g2 c) = f c + h c + (g1 c + g2 c) by lib_nat)

theorem dg_smul (k : Nat) : ∀ (d : Nat) (f : Nat → Nat), Dg d f → Dg d (fun c => k * f c)
  | 0, f, hf => fun c => by
    show k * f c = k * f 0
    rw [hf c]
  | d + 1, f, hf => by
    obtain ⟨g, hg, hs⟩ := hf
    refine ⟨fun c => k * g c, dg_smul k d g hg, fun c => ?_⟩
    show k * f (c + 1) = k * f c + k * g c
    rw [hs c]; exact Nat.left_distrib k (f c) (g c)

theorem dg_shift : ∀ (d : Nat) (f : Nat → Nat), Dg d f → Dg d (fun c => f (c + 1))
  | 0, f, hf => fun c => by
    show f (c + 1) = f (0 + 1)
    rw [hf (c + 1), hf (0 + 1)]
  | d + 1, f, hf => by
    obtain ⟨g, hg, hs⟩ := hf
    exact ⟨fun c => g (c + 1), dg_shift d g hg, fun c => hs (c + 1)⟩

theorem dg_mul_succ (d1 : Nat)
    (IH : ∀ (d2 : Nat) (f h : Nat → Nat), Dg d1 f → Dg d2 h → Dg (d1 + d2) (fun c => f c * h c)) :
    ∀ (d2 : Nat) (f h : Nat → Nat), Dg (d1 + 1) f → Dg d2 h → Dg (d1 + 1 + d2) (fun c => f c * h c)
  | 0, f, h, hf, hh =>
    dg_congr (d1 + 1) (fun c => h 0 * f c) _ (fun c => by rw [hh c]; exact Nat.mul_comm (h 0) (f c))
      (dg_smul (h 0) (d1 + 1) f hf)
  | d2 + 1, f, h, hf, hh => by
    obtain ⟨g1, hg1, hs1⟩ := hf
    obtain ⟨g2, hg2, hs2⟩ := hh
    have t1 : Dg (d1 + (d2 + 1)) (fun c => g1 c * h (c + 1)) :=
      IH (d2 + 1) g1 (fun c => h (c + 1)) hg1 (dg_shift (d2 + 1) h ⟨g2, hg2, hs2⟩)
    have t2 : Dg (d1 + 1 + d2) (fun c => f c * g2 c) := dg_mul_succ d1 IH d2 f g2 ⟨g1, hg1, hs1⟩ hg2
    have e : d1 + (d2 + 1) = d1 + 1 + d2 := (Nat.succ_add d1 d2).symm
    refine ⟨fun c => g1 c * h (c + 1) + f c * g2 c, dg_add (d1 + 1 + d2) _ _ (e ▸ t1) t2, fun c => ?_⟩
    show f (c + 1) * h (c + 1) = f c * h c + (g1 c * h (c + 1) + f c * g2 c)
    rw [hs1 c, hs2 c]
    exact (show (f c + g1 c) * (h c + g2 c) = f c * h c + (g1 c * (h c + g2 c) + f c * g2 c) by lib_nat)

/-- **Products: binomial degrees add.** -/
theorem dg_mul : ∀ (d1 d2 : Nat) (f h : Nat → Nat), Dg d1 f → Dg d2 h → Dg (d1 + d2) (fun c => f c * h c)
  | 0, d2, f, h, hf, hh => by
    refine (Nat.zero_add d2).symm ▸ ?_
    exact dg_congr d2 (fun c => f 0 * h c) _ (fun c => by rw [hf c]) (dg_smul (f 0) d2 h hh)
  | d1 + 1, d2, f, h, hf, hh => dg_mul_succ d1 (dg_mul d1) d2 f h hf hh

theorem ch_zero : ∀ c, ch c 0 = 1
  | 0 => rfl
  | _ + 1 => rfl

/-- **c ↦ C(c, u) has binomial degree u.** -/
theorem dg_ch : ∀ u, Dg u (fun c => ch c u)
  | 0 => fun c => (ch_zero c).trans (ch_zero 0).symm
  | u + 1 => ⟨fun c => ch c u, dg_ch u, fun c => Nat.add_comm (ch c u) (ch c (u + 1))⟩

/-- Σ_{u ≤ d} q u · C(c, u). -/
def bs (q : Nat → Nat) : Nat → Nat → Nat
  | 0, _ => q 0
  | d + 1, c => bs q d c + q (d + 1) * ch c (d + 1)

theorem bs_zero (q : Nat → Nat) : ∀ d, bs q d 0 = q 0
  | 0 => rfl
  | d + 1 => by
    show bs q d 0 + q (d + 1) * 0 = q 0
    rw [bs_zero q d]; rfl

theorem bs_step (q : Nat → Nat) (c : Nat) : ∀ d, bs q (d + 1) (c + 1) = bs q (d + 1) c + bs (fun u => q (u + 1)) d c
  | 0 => by
    show q 0 + q 1 * (ch c 0 + ch c 1) = q 0 + q 1 * ch c 1 + q 1
    rw [ch_zero c]
    generalize ch c 1 = X
    lib_nat
  | d + 1 => by
    show bs q (d + 1) (c + 1) + q (d + 2) * (ch c (d + 1) + ch c (d + 2))
      = bs q (d + 1) c + q (d + 2) * ch c (d + 2) + (bs (fun u => q (u + 1)) d c + q (d + 2) * ch c (d + 1))
    rw [bs_step q c d]
    generalize bs q (d + 1) c = A
    generalize bs (fun u => q (u + 1)) d c = B
    generalize q (d + 2) = Q
    generalize ch c (d + 1) = X
    generalize ch c (d + 2) = Y
    lib_nat

/-- **Newton's forward form.** A function of binomial degree d is Σ_{u ≤ d} q u · C(c, u). -/
theorem newton : ∀ (d : Nat) (f : Nat → Nat), Dg d f → ∃ q : Nat → Nat, ∀ c, f c = bs q d c
  | 0, f, hf => ⟨fun _ => f 0, fun c => hf c⟩
  | d + 1, f, hf => by
    obtain ⟨g, hg, hs⟩ := hf
    obtain ⟨q', hq'⟩ := newton d g hg
    let q : Nat → Nat := fun u => match u with
      | 0 => f 0
      | u + 1 => q' u
    have key : ∀ c, f c = bs q (d + 1) c := by
      intro c
      induction c with
      | zero => exact (bs_zero q (d + 1)).symm
      | succ c ih =>
        rw [hs c, bs_step q c d, ih, hq' c]
    exact ⟨q, key⟩

end LibAccBinDeg

#print axioms LibAccBinDeg.dg_congr
#print axioms LibAccBinDeg.dg_const
#print axioms LibAccBinDeg.dg_mono
#print axioms LibAccBinDeg.dg_add
#print axioms LibAccBinDeg.dg_smul
#print axioms LibAccBinDeg.dg_shift
#print axioms LibAccBinDeg.dg_mul_succ
#print axioms LibAccBinDeg.dg_mul
#print axioms LibAccBinDeg.ch_zero
#print axioms LibAccBinDeg.dg_ch
#print axioms LibAccBinDeg.bs_zero
#print axioms LibAccBinDeg.bs_step
#print axioms LibAccBinDeg.newton
