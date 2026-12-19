/-
  lib/GaugeClass.lean — T46 shared library: the number of characters equals the number of conjugacy classes, by counting
  commuting pairs in two ways: the torus (lib/GaugeTorus) and Burnside's lemma (lib/Burnside).
    cjA          conjugation as a group action
    comm_burn    #{(a, b) : [a, b] = 1} = |G| (number of classes)
    num_char     number of characters = number of conjugacy classes
    orb_of_chk   a Boolean test for one conjugacy class
    s3_classes   the three classes of S_3, counted by its character table
  The characters are any family with the hypotheses of lib/GaugeInt; the classes are a list of orbits whose
  concatenation lists the group.  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.GaugeTorus
import lib.Burnside

namespace LibGaugeClass
open LibSum LibSemi LibGS LibLegSum LibGroupConv LibBurnside LibGaugeGenus LibGaugeInt LibGaugeFS

variable {G : Type} (Gp : Grp G)

/-- Conjugation. -/
def cjA : Act Gp G where
  act := fun b t => Gp.mul (Gp.mul b t) (Gp.inv b)
  act_one := fun x => by rw [Gp.one_mul]; exact (congrArg (Gp.mul x) ((Gp.one_mul _).symm.trans (Gp.mul_inv Gp.one))).trans (Gp.mul_one x)
  act_mul := fun g h x => (LibGaugePunct.cj_cj Gp g h x).symm

theorem cast_sum {A : Type} (f : A → Nat) : ∀ l : List A, sum Zs (fun a => Int.ofNat (f a)) l = Int.ofNat (LibGS.S f l)
  | [] => rfl
  | a :: l => by show Int.ofNat (f a) + sum Zs (fun a => Int.ofNat (f a)) l = _; rw [cast_sum f l]; rfl

theorem card {A : Type} : ∀ l : List A, sum Zs (fun _ => Zs.one) l = Int.ofNat l.length
  | [] => rfl
  | a :: l => by
    show 1 + sum Zs (fun _ => Zs.one) l = _
    rw [card l]; exact congrArg Int.ofNat (show 1 + l.length = l.length + 1 by lib_nat)

variable [DecidableEq G]

theorem dlt_comm (a b : G) : dlt Zs Gp (Gp.mul (Gp.mul (Gp.mul a b) (Gp.inv a)) (Gp.mul (Gp.inv b) Gp.one))
    = Int.ofNat (ind (decide ((cjA Gp).act a b = b))) := by
  have e : decide (Gp.mul (Gp.mul (Gp.mul a b) (Gp.inv a)) (Gp.mul (Gp.inv b) Gp.one) = Gp.one)
      = decide ((cjA Gp).act a b = b) := by
    rw [Gp.mul_one]
    refine decide_congr (fun h => ?_) (fun h => ?_)
    · show Gp.mul (Gp.mul a b) (Gp.inv a) = b
      have h2 := congrArg (fun z => Gp.mul z b) h
      exact (Gp.mul_one _).symm.trans ((congrArg (Gp.mul _) (Gp.inv_mul b).symm).trans ((Gp.assoc _ _ _).symm.trans (h2.trans (Gp.one_mul b))))
    · exact (congrArg (fun z => Gp.mul z (Gp.inv b)) h).trans (Gp.mul_inv b)
  unfold dlt
  rw [e]
  cases decide ((cjA Gp).act a b = b) <;> rfl

/-- **Commuting pairs by Burnside's lemma.** -/
theorem comm_burn (orbs : List (List G)) (hG : ∀ z, OneHot (join orbs) z) (ho : ∀ O, O ∈ orbs → IsOrbit Gp (cjA Gp) O) :
    LibGaugeGenus.S Zs Gp (join orbs) (dlt Zs Gp) 1 Gp.one = Int.ofNat (orbs.length * (join orbs).length) := by
  rw [← burnside Gp (cjA Gp) (join orbs) hG orbs ho, ← cast_sum]
  show sum Zs (fun a => sum Zs (fun b => dlt Zs Gp (Gp.mul (Gp.mul (Gp.mul a b) (Gp.inv a)) (Gp.mul (Gp.inv b) Gp.one))) (join orbs)) (join orbs) = _
  exact sum_ext Zs _ _ (fun a => (sum_ext Zs _ _ (fun b => dlt_comm Gp a b) _).trans (cast_sum _ _)) _

/-- **The number of characters is the number of conjugacy classes.** -/
theorem num_char (orbs : List (List G)) (hG : ∀ z, OneHot (join orbs) z) (ho : ∀ O, O ∈ orbs → IsOrbit Gp (cjA Gp) O)
    {J : Type} (lr : List J) (χ : J → G → Int) (d m : J → Int)
    (C : ∀ s x, conv Zs Gp (join orbs) (χ s) (χ s) x = Zs.mul (m s) (χ s x))
    (A : ∀ s a y, sum Zs (fun b => χ s (Gp.mul (Gp.mul (Gp.mul b a) (Gp.inv b)) y)) (join orbs) = Zs.mul (m s) (Zs.mul (χ s a) (χ s y)))
    (reg : ∀ x, sum Zs (fun s => Zs.mul (d s) (χ s x)) lr = Zs.mul (sum Zs (fun _ => Zs.one) (join orbs)) (indK Zs (decide (x = Gp.one))))
    (hm : ∀ s, d s * m s = sum Zs (fun _ => Zs.one) (join orbs)) (hN : sum Zs (fun _ => Zs.one) (join orbs) ≠ 0)
    (h1 : ∀ s, χ s Gp.one = d s) : lr.length = orbs.length := by
  have e := (LibGaugeTorus.torus Gp (join orbs) lr χ d m C A reg hm hN h1).symm.trans (comm_burn Gp orbs hG ho)
  have e2 : sum Zs (fun _ => Zs.one) (join orbs) * Int.ofNat lr.length = sum Zs (fun _ => Zs.one) (join orbs) * Int.ofNat orbs.length := by
    rw [← card lr]
    refine e.trans ?_
    rw [card (join orbs)]
    exact congrArg Int.ofNat (show orbs.length * (join orbs).length = (join orbs).length * orbs.length by lib_nat)
  exact Int.ofNat.inj (cancel _ _ _ hN e2)

/-! ## A Boolean test for classes -/

def allL {A : Type} (p : A → Bool) : List A → Bool
  | [] => true
  | a :: l => cond (p a) (allL p l) false

def exL {A : Type} (p : A → Bool) : List A → Bool
  | [] => false
  | a :: l => cond (p a) true (exL p l)

theorem allL_spec {A : Type} (p : A → Bool) : ∀ l : List A, allL p l = true → ∀ a, a ∈ l → p a = true
  | a :: l, h, b, hb => by
    cases e : p a with
    | false => have h' : cond (p a) (allL p l) false = true := h; rw [e] at h'; exact Bool.noConfusion h'
    | true =>
      have h' : cond (p a) (allL p l) false = true := h
      rw [e] at h'
      cases hb with
      | head => exact e
      | tail _ hb => exact allL_spec p l h' b hb

theorem exL_spec {A : Type} (p : A → Bool) : ∀ l : List A, exL p l = true → ∃ a, p a = true
  | a :: l, h => by
    cases e : p a with
    | true => exact ⟨a, e⟩
    | false => have h' : cond (p a) true (exL p l) = true := h; rw [e] at h'; exact exL_spec p l h'

/-- Test that O is one conjugacy class. -/
def chk (els O : List G) : Bool :=
  allL (fun x => allL (fun g => decide (LibGS.S (fun y => ind (decide ((cjA Gp).act g x = y))) O = 1)) els) O

def chkT (els O : List G) : Bool := allL (fun x => allL (fun y => exL (fun g => decide (y = (cjA Gp).act g x)) els) O) O

/-- **The test is sound.** -/
theorem orb_of_chk (els : List G) (hm : ∀ g, g ∈ els) (O : List G) (h0 : O ≠ []) (h1 : chk Gp els O = true) (h2 : chkT Gp els O = true) :
    IsOrbit Gp (cjA Gp) O :=
  ⟨h0, fun x hx g => of_decide_eq_true (allL_spec _ els (allL_spec _ O h1 x hx) g (hm g)),
    fun x y hx hy => (exL_spec _ els (allL_spec _ O (allL_spec _ O h2 x hx) y hy)).elim (fun g hg => ⟨g, of_decide_eq_true hg⟩)⟩

/-- Conjugacy classes of S_3. -/
def oS3 : List (List (Z3 × Bool)) := [[(.z, false)], [(.o, false), (.t, false)], [(.z, true), (.o, true), (.t, true)]]

theorem mS3' (g : Z3 × Bool) : g ∈ eS3 := by
  obtain ⟨a, b⟩ := g
  cases a <;> cases b <;> repeat (first | exact List.Mem.head _ | apply List.Mem.tail)

/-- **S_3 has as many classes as characters.** -/
theorem s3_classes : (∀ O, O ∈ oS3 → IsOrbit S3 (cjA S3) O) ∧ oS3.length = 3 := by
  have ho : ∀ O, O ∈ oS3 → IsOrbit S3 (cjA S3) O := fun O hO => by
    cases hO with
    | head => exact orb_of_chk S3 eS3 mS3' _ (fun h => nomatch h) (by decide) (by decide)
    | tail _ hO => cases hO with
      | head => exact orb_of_chk S3 eS3 mS3' _ (fun h => nomatch h) (by decide) (by decide)
      | tail _ hO => cases hO with
        | head => exact orb_of_chk S3 eS3 mS3' _ (fun h => nomatch h) (by decide) (by decide)
        | tail _ hO => exact nomatch hO
  exact ⟨ho, (num_char S3 oS3 (fun z => by obtain ⟨a, b⟩ := z; cases a <;> cases b <;> rfl) ho [.z, .o, .t] cS3 dS3 mS3
    s3_C s3_A s3_reg (fun s => by cases s <;> decide) (by decide) (fun s => by cases s <;> rfl)).symm⟩

end LibGaugeClass

#print axioms LibGaugeClass.cast_sum
#print axioms LibGaugeClass.card
#print axioms LibGaugeClass.dlt_comm
#print axioms LibGaugeClass.comm_burn
#print axioms LibGaugeClass.num_char
#print axioms LibGaugeClass.allL_spec
#print axioms LibGaugeClass.exL_spec
#print axioms LibGaugeClass.orb_of_chk
#print axioms LibGaugeClass.mS3'
#print axioms LibGaugeClass.s3_classes
