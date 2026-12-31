/-
  ym/SiteRed — T45, CL1-b3 (Band0, the change of the loss in β, step 47m-17l15e1): the sites of the box of ym/GBox with four equal sides l + 1, and the reduction from ℕ⁴.
    Si       the sites, σ_k the next site of ym/GBox in the direction k, τ_k the site before;  st, ts: they are inverse to each other
    red      the reduction of a point of ℕ⁴, each coordinate counted with the period l + 1;  red_u, red_d: it commutes with the shifts;  red_s: it is the identity on the box
    per      a function of the sites continued by the reduction has the period of the box
    cov      **ym/FreeLift for this box without the hypothesis on the reduction**: for a source with |f| ≤ s, Σ s = 1, the covariant average after (N_j + b) + (N_j + a) steps has length at most
             2 · 2^(−4 j) at every site, for every field of unit quaternions on the links
  The observables of DefClos.FamB are not treated here.  FamB, Band0, OneCell and T45 stay open.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.FreeLift
import ym.GBox

namespace SiteRed

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open TwistGap BlkProd CycAve FreeDec DiaMag FreeKer FreeLift
open TwistBox (St inc inc_lt)
open GBox (nx InS nx_in)
open SU2Char (cN)
open NashSeq (Nn)

/-- the coordinate before -/
def dc (l : Nat) : Nat → Nat
  | 0 => l
  | x + 1 => x

theorem inc_nt (l x : Nat) : inc (l + 1) x = nt l x := by
  unfold nt WordPol.ch
  cases Nat.decEq x l with
  | isTrue e =>
    unfold inc
    exact if_pos (congrArg Nat.succ e)
  | isFalse e =>
    unfold inc
    exact if_neg (fun q => e (Nat.succ.inj q))

theorem nt_l (l : Nat) : nt l l = 0 := by
  unfold nt WordPol.ch
  cases Nat.decEq l l with
  | isTrue _ => rfl
  | isFalse e => exact absurd rfl e
theorem nt_n (l x : Nat) (h : x ≠ l) : nt l x = x + 1 := by
  unfold nt WordPol.ch
  cases Nat.decEq x l with
  | isTrue e => exact absurd e h
  | isFalse _ => rfl

theorem dc_le (l x : Nat) (h : x ≤ l) : dc l x ≤ l := by
  cases x with
  | zero => exact Nat.le_refl l
  | succ x => exact Nat.le_of_succ_le h

/-- after the one before -/
theorem nt_dc (l x : Nat) (h : x ≤ l) : nt l (dc l x) = x := by
  cases x with
  | zero => exact nt_l l
  | succ x => exact nt_n l x (fun e => by
      rw [e] at h
      exact Nat.not_succ_le_self l h)
/-- before the next one -/
theorem dc_nt (l x : Nat) : dc l (nt l x) = x := by
  cases Nat.decEq x l with
  | isTrue e =>
    rw [e, nt_l]
    rfl
  | isFalse e =>
    rw [nt_n l x e]
    rfl

theorem ct_le (l : Nat) : ∀ x, ct l x ≤ l
  | 0 => Nat.zero_le l
  | x + 1 => by
    show nt l (ct l x) ≤ l
    cases Nat.decEq (ct l x) l with
    | isTrue e =>
      rw [e, nt_l]
      exact Nat.zero_le l
    | isFalse e =>
      rw [nt_n l _ e]
      cases Nat.eq_or_lt_of_le (ct_le l x) with
      | inl a => exact absurd a e
      | inr a => exact a

/-- l steps forward are one step back -/
theorem ct_d (l x : Nat) : ct l (x + l) = dc l (ct l x) := by
  have a : nt l (ct l (x + l)) = ct l x := ct_p l x
  rw [← a, dc_nt]

/-! ## the sites -/

section
variable (l : Nat)

/-- the sides -/
def sd : St := (l + 1, l + 1, l + 1, l + 1)
/-- **the sites** -/
def Si : Type := { z : St // InS (sd l) z }

/-- the site before -/
def bx (z : St) : Nat → St
  | 0 => (dc l z.1, z.2.1, z.2.2.1, z.2.2.2)
  | 1 => (z.1, dc l z.2.1, z.2.2.1, z.2.2.2)
  | 2 => (z.1, z.2.1, dc l z.2.2.1, z.2.2.2)
  | _ + 3 => (z.1, z.2.1, z.2.2.1, dc l z.2.2.2)

theorem dl (x : Nat) (h : x < l + 1) : dc l x < l + 1 := Nat.lt_succ_of_le (dc_le l x (Nat.le_of_lt_succ h))

theorem bx_in (z : St) (h : InS (sd l) z) : ∀ k, InS (sd l) (bx l z k)
  | 0 => ⟨dl l _ h.1, h.2⟩
  | 1 => ⟨h.1, dl l _ h.2.1, h.2.2⟩
  | 2 => ⟨h.1, h.2.1, dl l _ h.2.2.1, h.2.2.2⟩
  | _ + 3 => ⟨h.1, h.2.1, h.2.2.1, dl l _ h.2.2.2⟩

def sg (k : Nat) (z : Si l) : Si l := ⟨nx (sd l) z.1 k, nx_in _ _ z.2 k⟩
def ta (k : Nat) (z : Si l) : Si l := ⟨bx l z.1 k, bx_in l _ z.2 k⟩

theorem id1 (x : Nat) (h : x < l + 1) : inc (l + 1) (dc l x) = x := (inc_nt l _).trans (nt_dc l x (Nat.le_of_lt_succ h))
theorem di1 (x : Nat) : dc l (inc (l + 1) x) = x := (congrArg (dc l) (inc_nt l x)).trans (dc_nt l x)

theorem st (k : Nat) (z : Si l) : sg l k (ta l k z) = z := by
  obtain ⟨⟨a, b, c, d⟩, h⟩ := z
  apply Subtype.ext
  match k with
  | 0 => exact congrArg (fun q => (q, b, c, d)) (id1 l a h.1)
  | 1 => exact congrArg (fun q => (a, q, c, d)) (id1 l b h.2.1)
  | 2 => exact congrArg (fun q => (a, b, q, d)) (id1 l c h.2.2.1)
  | _ + 3 => exact congrArg (fun q => (a, b, c, q)) (id1 l d h.2.2.2)
theorem ts (k : Nat) (z : Si l) : ta l k (sg l k z) = z := by
  obtain ⟨⟨a, b, c, d⟩, h⟩ := z
  apply Subtype.ext
  match k with
  | 0 => exact congrArg (fun q => (q, b, c, d)) (di1 l a)
  | 1 => exact congrArg (fun q => (a, q, c, d)) (di1 l b)
  | 2 => exact congrArg (fun q => (a, b, q, d)) (di1 l c)
  | _ + 3 => exact congrArg (fun q => (a, b, c, q)) (di1 l d)

/-- **the reduction** -/
def red (b : B4) : Si l := ⟨(ct l b.1, ct l b.2.1, ct l b.2.2.1, ct l b.2.2.2.1),
  ⟨Nat.lt_succ_of_le (ct_le l _), Nat.lt_succ_of_le (ct_le l _), Nat.lt_succ_of_le (ct_le l _), Nat.lt_succ_of_le (ct_le l _)⟩⟩

theorem red_u (k : Nat) (hk : k < 4) (b : B4) : red l (U4 k b) = sg l k (red l b) := by
  obtain ⟨x, y, z, w, _⟩ := b
  apply Subtype.ext
  match k, hk with
  | 0, _ => exact congrArg (fun q => (q, ct l y, ct l z, ct l w)) (inc_nt l (ct l x)).symm
  | 1, _ => exact congrArg (fun q => (ct l x, q, ct l z, ct l w)) (inc_nt l (ct l y)).symm
  | 2, _ => exact congrArg (fun q => (ct l x, ct l y, q, ct l w)) (inc_nt l (ct l z)).symm
  | 3, _ => exact congrArg (fun q => (ct l x, ct l y, ct l z, q)) (inc_nt l (ct l w)).symm
  | n + 4, h => exact absurd h (fun q => Nat.not_lt_zero n (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ q)))))

theorem red_d (k : Nat) (hk : k < 4) (b : B4) : red l (D4 l k b) = ta l k (red l b) := by
  obtain ⟨x, y, z, w, _⟩ := b
  apply Subtype.ext
  match k, hk with
  | 0, _ => exact congrArg (fun q => (q, ct l y, ct l z, ct l w)) (ct_d l x)
  | 1, _ => exact congrArg (fun q => (ct l x, q, ct l z, ct l w)) (ct_d l y)
  | 2, _ => exact congrArg (fun q => (ct l x, ct l y, q, ct l w)) (ct_d l z)
  | 3, _ => exact congrArg (fun q => (ct l x, ct l y, ct l z, q)) (ct_d l w)
  | n + 4, h => exact absurd h (fun q => Nat.not_lt_zero n (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ q)))))

/-- the reduction is the identity on the box -/
theorem red_s (z : Si l) : red l (z.1.1, z.1.2.1, z.1.2.2.1, z.1.2.2.2, ()) = z := by
  obtain ⟨⟨a, b, c, d⟩, h⟩ := z
  apply Subtype.ext
  show (ct l a, ct l b, ct l c, ct l d) = (a, b, c, d)
  rw [ct_x l a (Nat.le_of_lt_succ h.1), ct_x l b (Nat.le_of_lt_succ h.2.1), ct_x l c (Nat.le_of_lt_succ h.2.2.1), ct_x l d (Nat.le_of_lt_succ h.2.2.2)]

theorem r_e (x x' y y' z z' w w' : Nat) (e1 : ct l x = ct l x') (e2 : ct l y = ct l y') (e3 : ct l z = ct l z') (e4 : ct l w = ct l w') : red l (x, y, z, w, ()) = red l (x', y', z', w', ()) := by
  apply Subtype.ext
  show (ct l x, ct l y, ct l z, ct l w) = (ct l x', ct l y', ct l z', ct l w')
  rw [e1, e2, e3, e4]

/-- **the continued functions are periodic** -/
theorem per (s : Si l → Q) : Pr4 l (fun b => s (red l b)) :=
  ⟨fun x => ⟨fun y => ⟨fun z => ⟨fun _ => trivial, fun w _ => congrArg s (r_e l x x y y z z _ _ rfl rfl rfl (ct_p l w))⟩,
    fun z b => congrArg s (r_e l x x y y _ _ b.1 b.1 rfl rfl (ct_p l z) rfl)⟩,
    fun y b => congrArg s (r_e l x x _ _ b.1 b.1 b.2.1 b.2.1 rfl (ct_p l y) rfl rfl)⟩,
    fun x b => congrArg s (r_e l _ _ b.1 b.1 b.2.1 b.2.1 b.2.2.1 b.2.2.1 (ct_p l x) rfl rfl rfl)⟩

/-- **the covariant averages of a local source on the box** -/
theorem cov (u : Nat → Si l → H4 Q) (hu : ∀ k x, qn ratR (u k x) = ratR.one) (J : Nat) (hL : ∃ m, l + 1 = m * n2 J) (x0 : Nat) (h16 : ∃ i, x0 = 16 + i) (t : Q)
    (ht : ratR.mul (cN ratR x0) t = ratR.one) (f : Si l → V3 Q) (s : Si l → Q) (hM : Mj f s) (h1 : I4 (l + 1) (fun b => s (red l b)) = ratR.one) (j : Nat) (hj : ∃ i, J = j + i) (a b : Nat) (z : Si l) :
    ratO.le (nr ratR (Hn (CurvTel.nb u (sg l) (ta l) t dr) f ((Nn x0 j + b) + (Nn x0 j + a)) z)) (ratR.mul (ratR.add (vj j) (vj j)) (ratR.add (vj j) (vj j))) := by
  have q := FreeLift.cov u (sg l) (ta l) hu (st l) l (red l) (red_u l) (red_d l) J hL x0 h16 t ht f s hM (per l s) h1 j hj a b z.1.1 z.1.2.1 z.1.2.2.1 z.1.2.2.2
    (Nat.le_of_lt_succ z.2.1) (Nat.le_of_lt_succ z.2.2.1) (Nat.le_of_lt_succ z.2.2.2.1) (Nat.le_of_lt_succ z.2.2.2.2)
  rw [red_s] at q
  exact q
end

end SiteRed
#print axioms SiteRed.inc_nt
#print axioms SiteRed.nt_l
#print axioms SiteRed.nt_n
#print axioms SiteRed.dc_le
#print axioms SiteRed.nt_dc
#print axioms SiteRed.dc_nt
#print axioms SiteRed.ct_le
#print axioms SiteRed.ct_d
#print axioms SiteRed.dl
#print axioms SiteRed.bx_in
#print axioms SiteRed.id1
#print axioms SiteRed.di1
#print axioms SiteRed.st
#print axioms SiteRed.ts
#print axioms SiteRed.red_u
#print axioms SiteRed.red_d
#print axioms SiteRed.red_s
#print axioms SiteRed.r_e
#print axioms SiteRed.per
#print axioms SiteRed.cov
