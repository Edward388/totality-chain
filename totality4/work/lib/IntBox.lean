/-
  lib/IntBox.lean — T46 shared library (G1517): counting lattice points of ℤ² in a box [−B, B]².

    ieq, ieq_self, eq_of_ieq, ieq_false   Boolean equality on Int by cases (no axioms)
    enc1 B x        Nat code of x ∈ [−B, B] in [0, 2B];   dz B X = X − B its inverse
    enc1_spec       |x| ≤ B ⇒ enc1 B x ≤ 2B and dz B (enc1 B x) = x
    dz_spec         X ≤ 2B ⇒ |dz B X| ≤ B and enc1 B (dz B X) = X
    CntZ P B        #{(x, y) ∈ [−B, B]² : P x y}
    count_bij_Z     mutually inverse maps between {P} ⊂ [−B, B]² and {Q} ⊂ [−B', B']²  ⇒  CntZ P B = CntZ Q B'
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.CountBij
import lib.R2Quad

namespace LibIntBox
open LibMod LibSumScale LibCountBij

def ieq (a b : Int) : Bool :=
  match a with
  | Int.ofNat x => (match b with
    | Int.ofNat y => Nat.beq x y
    | Int.negSucc _ => false)
  | Int.negSucc x => (match b with
    | Int.ofNat _ => false
    | Int.negSucc y => Nat.beq x y)

theorem ieq_self : ∀ a : Int, ieq a a = true
  | Int.ofNat x => LibMod.beq_self x
  | Int.negSucc x => LibMod.beq_self x

theorem eq_of_ieq : ∀ {a b : Int}, ieq a b = true → a = b
  | Int.ofNat _, Int.ofNat _, h => congrArg Int.ofNat (Nat.eq_of_beq_eq_true h)
  | Int.negSucc _, Int.negSucc _, h => congrArg Int.negSucc (Nat.eq_of_beq_eq_true h)
  | Int.ofNat _, Int.negSucc _, h => Bool.noConfusion h
  | Int.negSucc _, Int.ofNat _, h => Bool.noConfusion h

theorem ieq_false {a b : Int} (h : a ≠ b) : ieq a b = false := by
  cases e : ieq a b
  · rfl
  · exact absurd (eq_of_ieq e) h

def enc1 (B : Nat) : Int → Nat
  | Int.ofNat m => B + m
  | Int.negSucc m => B - (m + 1)

def dz (B X : Nat) : Int := (X : Int) - (B : Int)

theorem le_of_add_le : ∀ a {b c : Nat}, a + b ≤ a + c → b ≤ c
  | 0, b, c, h => by rw [Nat.zero_add, Nat.zero_add] at h; exact h
  | a + 1, b, c, h => by
    have e1 : a + 1 + b = (a + b) + 1 := by lib_nat
    have e2 : a + 1 + c = (a + c) + 1 := by lib_nat
    rw [e1, e2] at h
    exact le_of_add_le a (Nat.le_of_succ_le_succ h)

theorem negSucc_eq (m : Nat) : -((m : Int) + 1) = Int.negSucc m := rfl

theorem enc1_spec {B : Nat} : ∀ {x : Int}, x.natAbs ≤ B → enc1 B x ≤ B + B ∧ dz B (enc1 B x) = x
  | Int.ofNat m, h => ⟨Nat.add_le_add_left h B, by
      show ((B : Int) + (m : Int)) - (B : Int) = (m : Int); lib_int⟩
  | Int.negSucc m, h => by
    obtain ⟨c, hc⟩ := LibHeckeRel.ex_add (show m + 1 ≤ B from h)
    subst hc
    show c + (m + 1) - (m + 1) ≤ c + (m + 1) + (c + (m + 1)) ∧ dz (c + (m + 1)) (c + (m + 1) - (m + 1)) = Int.negSucc m
    rw [LibR2Quad.sub_of_add]
    refine ⟨Nat.le_trans (Nat.le_add_right c (m + 1)) (Nat.le_add_right _ _), ?_⟩
    show (c : Int) - ((c : Int) + ((m : Int) + 1)) = Int.negSucc m
    rw [← negSucc_eq]; lib_int

theorem dz_spec {B X : Nat} (h : X ≤ B + B) : (dz B X).natAbs ≤ B ∧ enc1 B (dz B X) = X := by
  cases Nat.lt_or_ge X B with
  | inl hlt =>
    obtain ⟨s, hs⟩ := LibHeckeRel.ex_add (Nat.le_of_lt hlt)
    cases s with
    | zero => rw [hs, Nat.zero_add] at hlt; exact absurd hlt (Nat.lt_irrefl _)
    | succ m =>
      have hv : dz B X = Int.negSucc m := by
        rw [hs]; show (X : Int) - ((m : Int) + 1 + (X : Int)) = Int.negSucc m
        rw [← negSucc_eq]; lib_int
      rw [hv]
      refine ⟨show m + 1 ≤ B by rw [hs]; exact Nat.le_add_right _ _, ?_⟩
      show B - (m + 1) = X
      rw [hs, LibTwoSqP2.sub_left]
  | inr hge =>
    obtain ⟨m, hm⟩ := LibHeckeRel.ex_add hge
    have hv : dz B X = Int.ofNat m := by
      rw [hm]; show ((m : Int) + (B : Int)) - (B : Int) = (m : Int); lib_int
    rw [hv]
    refine ⟨show m ≤ B from le_of_add_le B (by rw [show B + m = X by rw [hm]; lib_nat]; exact h), ?_⟩
    show B + m = X
    rw [hm]; lib_nat

def CntZ (P : Int → Int → Bool) (B : Nat) : Nat :=
  S1 (fun i => cond (P (dz B (dv (B + B + 1) i)) (dz B (md (B + B + 1) i))) 1 0) ((B + B + 1) * (B + B + 1))

theorem dv_lt {L i : Nat} (hi : i < L * L) : dv L i < L := by
  cases Nat.lt_or_ge (dv L i) L with
  | inl h => exact h
  | inr h => exact absurd (Nat.lt_of_lt_of_le hi (by rw [spec L i]; exact Nat.le_trans (Nat.mul_le_mul_left _ h) (Nat.le_add_right _ _))) (Nat.lt_irrefl _)

theorem coords {B i : Nat} (hi : i < (B + B + 1) * (B + B + 1)) :
    (dz B (dv (B + B + 1) i)).natAbs ≤ B ∧ (dz B (md (B + B + 1) i)).natAbs ≤ B
      ∧ (B + B + 1) * enc1 B (dz B (dv (B + B + 1) i)) + enc1 B (dz B (md (B + B + 1) i)) = i := by
  have h1 := dz_spec (B := B) (Nat.le_of_lt_succ (dv_lt hi))
  have h2 := dz_spec (B := B) (Nat.le_of_lt_succ (md_lt (n := B + B + 1) (Nat.zero_lt_succ _) i))
  refine ⟨h1.1, h2.1, ?_⟩
  rw [h1.2, h2.2]; exact (spec (B + B + 1) i).symm

theorem enc_dec {B : Nat} {x y : Int} (hx : x.natAbs ≤ B) (hy : y.natAbs ≤ B) :
    (B + B + 1) * enc1 B x + enc1 B y < (B + B + 1) * (B + B + 1)
      ∧ dz B (dv (B + B + 1) ((B + B + 1) * enc1 B x + enc1 B y)) = x
      ∧ dz B (md (B + B + 1) ((B + B + 1) * enc1 B x + enc1 B y)) = y := by
  have ex := enc1_spec hx
  have ey := enc1_spec hy
  have hY : enc1 B y < B + B + 1 := Nat.lt_succ_of_le ey.1
  refine ⟨LibTwoSqP2.enc_lt (Nat.lt_succ_of_le ex.1) hY, ?_, ?_⟩
  · rw [(LibTwoSqP2.dec hY).1]; exact ex.2
  · rw [(LibTwoSqP2.dec hY).2]; exact ey.2

theorem count_bij_Z (B B' : Nat) (P Q : Int → Int → Bool) (f g : Int → Int → Int × Int)
    (hf : ∀ x y, x.natAbs ≤ B → y.natAbs ≤ B → P x y = true →
      (f x y).1.natAbs ≤ B' ∧ (f x y).2.natAbs ≤ B' ∧ Q (f x y).1 (f x y).2 = true ∧ g (f x y).1 (f x y).2 = (x, y))
    (hg : ∀ x y, x.natAbs ≤ B' → y.natAbs ≤ B' → Q x y = true →
      (g x y).1.natAbs ≤ B ∧ (g x y).2.natAbs ≤ B ∧ P (g x y).1 (g x y).2 = true ∧ f (g x y).1 (g x y).2 = (x, y)) :
    CntZ P B = CntZ Q B' := by
  unfold CntZ
  refine count_bij _ _ (fun i => P (dz B (dv (B + B + 1) i)) (dz B (md (B + B + 1) i)))
    (fun j => Q (dz B' (dv (B' + B' + 1) j)) (dz B' (md (B' + B' + 1) j)))
    (fun i => (B' + B' + 1) * enc1 B' (f (dz B (dv (B + B + 1) i)) (dz B (md (B + B + 1) i))).1
      + enc1 B' (f (dz B (dv (B + B + 1) i)) (dz B (md (B + B + 1) i))).2)
    (fun j => (B + B + 1) * enc1 B (g (dz B' (dv (B' + B' + 1) j)) (dz B' (md (B' + B' + 1) j))).1
      + enc1 B (g (dz B' (dv (B' + B' + 1) j)) (dz B' (md (B' + B' + 1) j))).2)
    (fun i hi hp => ?_) (fun j hj hq => ?_) (fun j hj hq => ?_) (fun i hi hp => ?_)
  · obtain ⟨cx, cy, _⟩ := coords hi
    obtain ⟨h1, h2, hQ, _⟩ := hf _ _ cx cy hp
    obtain ⟨hlt, e1, e2⟩ := enc_dec h1 h2
    refine ⟨hlt, ?_⟩
    show Q (dz B' (dv (B' + B' + 1) _)) (dz B' (md (B' + B' + 1) _)) = true
    rw [e1, e2]; exact hQ
  · obtain ⟨cx, cy, _⟩ := coords hj
    obtain ⟨h1, h2, hP, _⟩ := hg _ _ cx cy hq
    obtain ⟨hlt, e1, e2⟩ := enc_dec h1 h2
    refine ⟨hlt, ?_⟩
    show P (dz B (dv (B + B + 1) _)) (dz B (md (B + B + 1) _)) = true
    rw [e1, e2]; exact hP
  · obtain ⟨cx, cy, ce⟩ := coords hj
    obtain ⟨h1, h2, _, hfg⟩ := hg _ _ cx cy hq
    obtain ⟨_, e1, e2⟩ := enc_dec h1 h2
    show (B' + B' + 1) * enc1 B' (f (dz B (dv (B + B + 1) _)) (dz B (md (B + B + 1) _))).1
      + enc1 B' (f (dz B (dv (B + B + 1) _)) (dz B (md (B + B + 1) _))).2 = j
    rw [e1, e2, hfg]; exact ce
  · obtain ⟨cx, cy, ce⟩ := coords hi
    obtain ⟨h1, h2, _, hgf⟩ := hf _ _ cx cy hp
    obtain ⟨_, e1, e2⟩ := enc_dec h1 h2
    show (B + B + 1) * enc1 B (g (dz B' (dv (B' + B' + 1) _)) (dz B' (md (B' + B' + 1) _))).1
      + enc1 B (g (dz B' (dv (B' + B' + 1) _)) (dz B' (md (B' + B' + 1) _))).2 = i
    rw [e1, e2, hgf]; exact ce

end LibIntBox

#print axioms LibIntBox.ieq_self
#print axioms LibIntBox.eq_of_ieq
#print axioms LibIntBox.ieq_false
#print axioms LibIntBox.le_of_add_le
#print axioms LibIntBox.negSucc_eq
#print axioms LibIntBox.enc1_spec
#print axioms LibIntBox.dz_spec
#print axioms LibIntBox.dv_lt
#print axioms LibIntBox.coords
#print axioms LibIntBox.enc_dec
#print axioms LibIntBox.count_bij_Z
