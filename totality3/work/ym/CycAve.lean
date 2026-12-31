/-
  ym/CycAve — T45, CL1-b3 (Band0, the change of the loss in β, step 47m-17l15d5): the averages S = 1 − h Δ on a box with periodic boundary.
    Cy       a sum P over the box, its energy E, a class Pr of periodic functions, the shifts U_k forward and D_k backward in d directions
    lapl     Δ f = Σ_k (2 f − f∘U_k − f∘D_k)
    par      P(f Δ f) = E f;   lsq: P((Δ f)²) ≤ 4 d E f
    mass     **P(S f) = P f**;   pos: S f ≥ 0 for f ≥ 0 and 2 d h ≤ 1
    drop     **P((S f)²) + h E f ≤ P(f²) for 4 d h ≤ 1**
    pt, up   one point, and one direction more: the sum over a period and the energy of ym/BlkProd
    c4       **the box of side l + 1 in four dimensions, with the sum I4 and the energy E4 of ym/BlkProd**
  With ym/BlkTor and ym/NashSeq this gives the decay of the sums of the squares of Sⁿ f; that step is not here.  DefClos.FamB, Band0 and T45 stay open.
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.BlkTor

namespace CycAve

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec PoinLine BlkProd BlkTor
open SU2Char (cN)
open ScaleSys (cn_0 sN)

/-- **a box with periodic boundary** -/
structure Cy {B : Type} (P E : (B → Q) → Q) (Pr : (B → Q) → Prop) (U D : Nat → B → B) (d : Nat) : Prop where
  s : Sf P
  pa : ∀ f g : B → Q, Pr f → Pr g → Pr (fun b => ratR.add (f b) (g b))
  pm : ∀ f g : B → Q, Pr f → Pr g → Pr (fun b => ratR.mul (f b) (g b))
  pc : ∀ c : Q, Pr (fun _ => c)
  pu : ∀ (k : Nat) (f : B → Q), Pr f → Pr (fun b => f (U k b))
  pd : ∀ (k : Nat) (f : B → Q), Pr f → Pr (fun b => f (D k b))
  iu : ∀ (k : Nat) (f : B → Q), k < d → Pr f → P (fun b => f (U k b)) = P f
  ud : ∀ (k : Nat) (f : B → Q), Pr f → ∀ b, f (U k (D k b)) = f b
  du : ∀ (k : Nat) (f : B → Q), Pr f → ∀ b, f (D k (U k b)) = f b
  en : ∀ f : B → Q, E f = sN (fun k => P (fun b => sq (sb (f (U k b)) (f b)))) d

section
variable {B : Type} (P E : (B → Q) → Q) (Pr : (B → Q) → Prop) (U D : Nat → B → B) (d : Nat) (h : Cy P E Pr U D d)

/-- the difference forward, and minus its difference backward -/
def wk (f : B → Q) (k : Nat) (b : B) : Q := sb (f (U k b)) (f b)
def vk (f : B → Q) (k : Nat) (b : B) : Q := sb (wk U f k (D k b)) (wk U f k b)
/-- the operator -/
def lapl (f : B → Q) (b : B) : Q := sN (fun k => vk U D f k b) d
/-- **the average** -/
def Sv (t : Q) (f : B → Q) (b : B) : Q := sb (f b) (ratR.mul t (lapl U D d f b))

include h in
theorem p_sb (f g : B → Q) : P (fun b => sb (f b) (g b)) = sb (P f) (P g) := by
  have a := h.s.ad f (fun b => ratR.mul (ratR.neg ratR.one) (g b))
  rw [h.s.sc] at a
  have e : P (fun b => sb (f b) (g b)) = P (fun b => ratR.add (f b) (ratR.mul (ratR.neg ratR.one) (g b))) := h.s.cg _ _ (fun b => by
    unfold sb
    lib_ring)
  rw [e, a]
  unfold sb
  lib_ring

include h in
theorem pr_sb (f g : B → Q) (hf : Pr f) (hg : Pr g) (cg : ∀ f g : B → Q, (∀ b, f b = g b) → Pr f → Pr g) : Pr (fun b => sb (f b) (g b)) :=
  cg _ _ (fun b => by
    unfold sb
    lib_ring) (h.pa _ _ hf (h.pm _ _ (h.pc (ratR.neg ratR.one)) hg))

variable (cg : ∀ f g : B → Q, (∀ b, f b = g b) → Pr f → Pr g)

include h cg in
theorem pr_w (f : B → Q) (hf : Pr f) (k : Nat) : Pr (wk U f k) := pr_sb P E Pr U D d h _ _ (h.pu k f hf) hf cg

include h in
/-- one shift moved to the other factor -/
theorem mv (f g : B → Q) (hf : Pr f) (hg : Pr g) (k : Nat) (hk : k < d) : P (fun b => ratR.mul (f b) (g (D k b))) = P (fun b => ratR.mul (f (U k b)) (g b)) := by
  have a := h.iu k (fun b => ratR.mul (f b) (g (D k b))) hk (h.pm _ _ hf (h.pd k g hg))
  rw [← a]
  exact h.s.cg _ _ (fun b => by rw [h.du k g hg])

include h cg in
/-- **the energy by parts** -/
theorem par (f : B → Q) (hf : Pr f) : P (fun b => ratR.mul (f b) (lapl U D d f b)) = E f := by
  rw [h.en]
  have a : P (fun b => ratR.mul (f b) (lapl U D d f b)) = P (fun b => sN (fun k => ratR.mul (f b) (vk U D f k b)) d) := h.s.cg _ _ (fun b => (s_m _ _ d).symm)
  rw [a, sf_s P h.s]
  refine s_cg _ _ d (fun k hk => ?_)
  have w := pr_w P E Pr U D d h cg f hf k
  have b : P (fun b => ratR.mul (f b) (vk U D f k b)) = P (fun b => sb (ratR.mul (f b) (wk U f k (D k b))) (ratR.mul (f b) (wk U f k b))) := h.s.cg _ _ (fun b => by
    unfold vk sb
    lib_ring)
  rw [b, p_sb P E Pr U D d h, mv P E Pr U D d h f _ hf w k hk, ← p_sb P E Pr U D d h]
  exact h.s.cg _ _ (fun b => by
    unfold wk sq sb
    lib_ring)

/-- (x − y)² ≤ 2 x² + 2 y² -/
theorem two2 (x y : Q) : ratO.le (sq (sb x y)) (ratR.add (ratR.add (sq x) (sq x)) (ratR.add (sq y) (sq y))) := by
  refine of_cert ratR ratO _ _ _ (sq0 (ratR.add x y)) ?_
  unfold sq sb
  lib_ring

theorem c4e (x : Q) : ratR.add (ratR.add x x) (ratR.add x x) = ratR.mul (cN ratR 4) x := by
  show _ = ratR.mul (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one ratR.zero)))) x
  lib_ring

include h cg in
/-- **the square of the operator** -/
theorem lsq (f : B → Q) (hf : Pr f) : ratO.le (P (fun b => sq (lapl U D d f b))) (ratR.mul (ratR.mul (cN ratR 4) (cN ratR d)) (E f)) := by
  have a := h.s.mo (fun b => sq (lapl U D d f b)) (fun b => ratR.mul (cN ratR d) (sN (fun k => sq (vk U D f k b)) d)) (fun b => cs _ d)
  refine ratO.le_trans _ _ _ a ?_
  rw [h.s.sc, sf_s P h.s]
  have b : ratO.le (sN (fun k => P (fun b => sq (vk U D f k b))) d) (sN (fun k => ratR.mul (cN ratR 4) (P (fun b => sq (wk U f k b)))) d) := s_mo _ _ d (fun k hk => by
    have w := pr_w P E Pr U D d h cg f hf k
    have m := h.s.mo (fun b => sq (vk U D f k b)) _ (fun b => two2 (wk U f k (D k b)) (wk U f k b))
    refine ratO.le_trans _ _ _ m (R2aAbs.leq ratR ratO _ _ ?_)
    rw [h.s.ad, h.s.ad, h.s.ad]
    have i : P (fun b => sq (wk U f k (D k b))) = P (fun b => sq (wk U f k b)) := by
      have j := h.iu k (fun b => sq (wk U f k (D k b))) hk (h.pd k _ (h.pm _ _ w w))
      rw [← j]
      exact h.s.cg _ _ (fun b => by rw [h.du k _ w])
    rw [i]
    exact c4e _)
  rw [s_m] at b
  rw [h.en]
  refine of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ (cn_0 d) (to_sub ratR ratO _ _ b)) ?_
  show ratR.add (ratR.mul (ratR.mul (cN ratR 4) (cN ratR d)) (sN (fun k => P (fun b => sq (wk U f k b))) d)) _ = _
  generalize sN (fun k => P (fun b => sq (wk U f k b))) d = x
  generalize sN (fun k => P (fun b => sq (vk U D f k b))) d = y
  generalize cN ratR 4 = c
  lib_ring

include h cg in
theorem e_0 (f : B → Q) : ratO.le ratR.zero (E f) := by
  rw [h.en]
  exact s_0 _ (fun k => sf_0 P h.s _ (fun _ => sq0 _)) d

include h cg in
/-- **the sum is kept** -/
theorem mass (t : Q) (f : B → Q) (hf : Pr f) : P (Sv U D d t f) = P f := by
  have a : P (Sv U D d t f) = sb (P f) (P (fun b => ratR.mul t (lapl U D d f b))) := p_sb P E Pr U D d h f _
  have z : P (fun b => lapl U D d f b) = ratR.zero := by
    have b : P (fun b => lapl U D d f b) = sN (fun k => P (fun b => vk U D f k b)) d := sf_s P h.s _ d
    rw [b, s_cg _ (fun _ => ratR.zero) d (fun k hk => ?_), s_c]
    · generalize cN ratR d = x
      lib_ring
    · have w := pr_w P E Pr U D d h cg f hf k
      have i : P (fun b => wk U f k (D k b)) = P (wk U f k) := by
        have j := h.iu k (fun b => wk U f k (D k b)) hk (h.pd k _ w)
        rw [← j]
        exact h.s.cg _ _ (fun b => h.du k _ w b)
      have q : P (fun b => vk U D f k b) = sb (P (fun b => wk U f k (D k b))) (P (wk U f k)) := p_sb P E Pr U D d h _ _
      rw [q, i]
      exact ratR.add_neg _
  rw [a, h.s.sc, z]
  unfold sb
  generalize P f = x
  lib_ring

include h cg in
/-- **the sum of the squares falls by h times the energy** -/
theorem drop (t : Q) (t0 : ratO.le ratR.zero t) (t1 : ratO.le (ratR.mul (ratR.mul (cN ratR 4) (cN ratR d)) t) ratR.one) (f : B → Q) (hf : Pr f) :
    ratO.le (ratR.add (P (fun b => sq (Sv U D d t f b))) (ratR.mul t (E f))) (P (fun b => sq (f b))) := by
  have e : P (fun b => sq (Sv U D d t f b)) = ratR.add (P (fun b => sq (f b))) (ratR.add (ratR.mul (ratR.neg (ratR.add t t)) (E f)) (ratR.mul (sq t) (P (fun b => sq (lapl U D d f b))))) := by
    rw [← par P E Pr U D d h cg f hf, ← h.s.sc, ← h.s.sc, ← h.s.ad, ← h.s.ad]
    exact h.s.cg _ _ (fun b => by
      unfold Sv
      generalize lapl U D d f b = x
      unfold sq sb
      lib_ring)
  have a := ratO.mul_nonneg _ _ (sq0 t) (to_sub ratR ratO _ _ (lsq P E Pr U D d h cg f hf))
  have b := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ t0 (e_0 P E Pr U D d h cg f)) (to_sub ratR ratO _ _ t1)
  refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ a b) ?_
  rw [e]
  generalize P (fun b => sq (lapl U D d f b)) = x
  generalize P (fun b => sq (f b)) = y
  generalize E f = z
  generalize ratR.mul (cN ratR 4) (cN ratR d) = c
  unfold sq
  lib_ring

include h in
/-- the operator without differences -/
theorem lap_e (f : B → Q) (hf : Pr f) (b : B) : lapl U D d f b = sb (ratR.mul (ratR.add (cN ratR d) (cN ratR d)) (f b)) (sN (fun k => ratR.add (f (U k b)) (f (D k b))) d) := by
  have a : lapl U D d f b = sN (fun k => ratR.add (ratR.add (f b) (f b)) (ratR.neg (ratR.add (f (U k b)) (f (D k b))))) d := s_cg _ _ d (fun k _ => by
    show sb (sb (f (U k (D k b))) (f (D k b))) (sb (f (U k b)) (f b)) = _
    rw [h.ud k f hf]
    unfold sb
    lib_ring)
  rw [a, s_ad, s_n, s_c]
  unfold sb
  lib_ring

include h in
/-- **averages of functions ≥ 0** -/
theorem pos (t : Q) (t0 : ratO.le ratR.zero t) (t1 : ratO.le (ratR.mul t (ratR.add (cN ratR d) (cN ratR d))) ratR.one) (f : B → Q) (hf : Pr f) (f0 : ∀ b, ratO.le ratR.zero (f b)) (b : B) :
    ratO.le ratR.zero (Sv U D d t f b) := by
  have a := ratO.mul_nonneg _ _ (to_sub ratR ratO _ _ t1) (f0 b)
  have c := ratO.mul_nonneg _ _ t0 (s_0 (fun k => ratR.add (f (U k b)) (f (D k b))) (fun k => nn_add ratR ratO _ _ (f0 _) (f0 _)) d)
  refine ratO.le_trans _ _ _ (nn_add ratR ratO _ _ a c) (R2aAbs.leq ratR ratO _ _ ?_)
  unfold Sv
  rw [lap_e P E Pr U D d h f hf]
  generalize sN (fun k => ratR.add (f (U k b)) (f (D k b))) d = x
  unfold sb
  lib_ring

include h cg in
theorem pr_S (t : Q) (f : B → Q) (hf : Pr f) : Pr (Sv U D d t f) := by
  have l : ∀ n, Pr (fun b => sN (fun k => vk U D f k b) n) := fun n => by
    induction n with
    | zero => exact h.pc ratR.zero
    | succ n ih =>
      have w := pr_w P E Pr U D d h cg f hf n
      exact h.pa _ _ ih (pr_sb P E Pr U D d h _ _ (h.pd n _ w) w cg)
  exact pr_sb P E Pr U D d h _ _ hf (h.pm _ _ (h.pc t) (l d)) cg
end

/-! ## one direction more -/

theorem s_fr (g : Nat → Q) : ∀ n, sN g (n + 1) = ratR.add (g 0) (sN (fun k => g (k + 1)) n)
  | 0 => by
    show ratR.add ratR.zero (g 0) = ratR.add (g 0) ratR.zero
    exact ratR.add_comm _ _
  | n + 1 => by
    show ratR.add (sN g (n + 1)) (g (n + 1)) = ratR.add (g 0) (ratR.add (sN (fun k => g (k + 1)) n) (g (n + 1)))
    rw [s_fr g n]
    exact ratR.add_assoc _ _ _

/-- a sum over a period -/
theorem s_pe (g : Nat → Q) (n : Nat) (h : g n = g 0) : sN (fun k => g (k + 1)) n = sN g n := by
  have a := s_fr g n
  have b : sN g (n + 1) = ratR.add (sN g n) (g 0) := by
    show ratR.add (sN g n) (g n) = _
    rw [h]
  rw [b] at a
  have c : ∀ x y z : Q, ratR.add x y = ratR.add y z → z = x := fun x y z e => by
    have e1 : z = ratR.add (ratR.add y z) (ratR.neg y) := by lib_ring
    rw [e1, ← e]
    lib_ring
  exact c _ _ _ a

theorem s_sw (G : Nat → Nat → Q) (n : Nat) : ∀ d, sN (fun i => sN (fun k => G i k) d) n = sN (fun k => sN (fun i => G i k) n) d
  | 0 => by
    show sN (fun _ => ratR.zero) n = ratR.zero
    rw [s_c]
    generalize cN ratR n = x
    lib_ring
  | d + 1 => by
    show sN (fun i => ratR.add (sN (fun k => G i k) d) (G i d)) n = ratR.add (sN (fun k => sN (fun i => G i k) n) d) (sN (fun i => G i d) n)
    rw [s_ad, s_sw G n d]

section
variable {B : Type} (l : Nat)

/-- the periodic functions with period l + 1 in the first direction -/
def Pu (Pr : (B → Q) → Prop) (F : Nat × B → Q) : Prop := (∀ x, Pr (fun b => F (x, b))) ∧ ∀ x b, F (x + (l + 1), b) = F (x, b)
/-- the shifts; backward is l steps forward -/
def Uu (U : Nat → B → B) : Nat → Nat × B → Nat × B
  | 0, a => (a.1 + 1, a.2)
  | k + 1, a => (a.1, U k a.2)
def Du (D : Nat → B → B) : Nat → Nat × B → Nat × B
  | 0, a => (a.1 + l, a.2)
  | k + 1, a => (a.1, D k a.2)

theorem cg_u (Pr : (B → Q) → Prop) (cg : ∀ f g : B → Q, (∀ b, f b = g b) → Pr f → Pr g) (F G : Nat × B → Q) (e : ∀ a, F a = G a) (h : Pu l Pr F) : Pu l Pr G :=
  ⟨fun x => cg _ _ (fun b => e (x, b)) (h.1 x), fun x b => by rw [← e, ← e]; exact h.2 x b⟩

variable (P E : (B → Q) → Q) (Pr : (B → Q) → Prop) (U D : Nat → B → B) (d : Nat) (h : Cy P E Pr U D d)

include h in
/-- **one direction more** -/
theorem up : Cy (Iu (l + 1) P) (Eu (l + 1) P E) (Pu l Pr) (Uu U) (Du l D) (d + 1) where
  s := sf_u P h.s (l + 1)
  pa := fun f g a b => ⟨fun x => h.pa _ _ (a.1 x) (b.1 x), fun x c => by
    show ratR.add (f (x + (l + 1), c)) (g (x + (l + 1), c)) = ratR.add (f (x, c)) (g (x, c))
    rw [a.2, b.2]⟩
  pm := fun f g a b => ⟨fun x => h.pm _ _ (a.1 x) (b.1 x), fun x c => by
    show ratR.mul (f (x + (l + 1), c)) (g (x + (l + 1), c)) = ratR.mul (f (x, c)) (g (x, c))
    rw [a.2, b.2]⟩
  pc := fun c => ⟨fun _ => h.pc c, fun _ _ => rfl⟩
  pu := fun k f a => by
    cases k with
    | zero => exact ⟨fun x => a.1 (x + 1), fun x c => by
        show f (x + (l + 1) + 1, c) = f (x + 1, c)
        have e : x + (l + 1) + 1 = (x + 1) + (l + 1) := congrArg Nat.succ (Nat.succ_add x l).symm
        rw [e]
        exact a.2 _ _⟩
    | succ k => exact ⟨fun x => h.pu k _ (a.1 x), fun x c => a.2 x (U k c)⟩
  pd := fun k f a => by
    cases k with
    | zero => exact ⟨fun x => a.1 (x + l), fun x c => by
        show f (x + (l + 1) + l, c) = f (x + l, c)
        rw [Nat.add_right_comm]
        exact a.2 _ _⟩
    | succ k => exact ⟨fun x => h.pd k _ (a.1 x), fun x c => a.2 x (D k c)⟩
  iu := fun k f hk a => by
    cases k with
    | zero => exact s_pe (fun x => P (fun b => f (x, b))) (l + 1) (h.s.cg _ _ (fun b => by
        have z := a.2 0 b
        rw [Nat.zero_add] at z
        exact z))
    | succ k => exact s_cg _ _ (l + 1) (fun x _ => h.iu k _ (Nat.lt_of_succ_lt_succ hk) (a.1 x))
  ud := fun k f a b => by
    cases k with
    | zero => exact a.2 b.1 b.2
    | succ k => exact h.ud k _ (a.1 b.1) b.2
  du := fun k f a b => by
    cases k with
    | zero =>
      show f (b.1 + 1 + l, b.2) = f (b.1, b.2)
      rw [Nat.succ_add]
      exact a.2 b.1 b.2
    | succ k => exact h.du k _ (a.1 b.1) b.2
  en := fun f => by
    rw [s_fr]
    refine congrArg (ratR.add _) ?_
    exact (s_cg _ _ (l + 1) (fun x _ => h.en (fun b => f (x, b)))).trans (s_sw (fun x k => P (fun b => sq (sb (f (x, U k b)) (f (x, b))))) (l + 1) d)
end

/-- one point -/
theorem pt : Cy (fun f : Unit → Q => f ()) (fun _ => ratR.zero) (fun _ => True) (fun _ b => b) (fun _ b => b) 0 :=
  ⟨sf_1, fun _ _ _ _ => trivial, fun _ _ _ _ => trivial, fun _ => trivial, fun _ _ _ => trivial, fun _ _ _ => trivial, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ => rfl⟩

/-! ## four directions -/

section
variable (l : Nat)

def Pr4 : (B4 → Q) → Prop := Pu l (Pu l (Pu l (Pu l (fun _ => True))))
def U4 : Nat → B4 → B4 := Uu (Uu (Uu (Uu (fun _ b => b))))
def D4 : Nat → B4 → B4 := Du l (Du l (Du l (Du l (fun _ b => b))))

/-- **the box of side l + 1 with periodic boundary** -/
theorem c4 : Cy (I4 (l + 1)) (E4 (l + 1)) (Pr4 l) U4 (D4 l) 4 := up l _ _ _ _ _ _ (up l _ _ _ _ _ _ (up l _ _ _ _ _ _ (up l _ _ _ _ _ _ pt)))
theorem cg4 : ∀ f g : B4 → Q, (∀ b, f b = g b) → Pr4 l f → Pr4 l g :=
  cg_u l _ (cg_u l _ (cg_u l _ (cg_u l _ (fun _ _ _ _ => trivial))))
end

end CycAve
#print axioms CycAve.p_sb
#print axioms CycAve.pr_sb
#print axioms CycAve.pr_w
#print axioms CycAve.mv
#print axioms CycAve.par
#print axioms CycAve.two2
#print axioms CycAve.c4e
#print axioms CycAve.lsq
#print axioms CycAve.e_0
#print axioms CycAve.mass
#print axioms CycAve.drop
#print axioms CycAve.lap_e
#print axioms CycAve.pos
#print axioms CycAve.pr_S
#print axioms CycAve.s_fr
#print axioms CycAve.s_pe
#print axioms CycAve.s_sw
#print axioms CycAve.cg_u
#print axioms CycAve.up
#print axioms CycAve.pt
#print axioms CycAve.c4
#print axioms CycAve.cg4
