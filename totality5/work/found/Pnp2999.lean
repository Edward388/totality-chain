/-
  T330 piece 2999. found/Pnp2999 -- cell 3, step C3-7 (s3, TL6b): code lengths of TL values.
  The empty VL value has code length 2 (nil_len), the number k has length 6k + 2 (cvN_len), a truth value at most 8
  (cvB_le). A list whose entries have codes of length at most m has a code of length at most |l| (2m + 2) + 2
  (vcL_le, with the entry bound given entrywise, AllLe, or uniformly, allLe_of). The environment code grows by
  2 |a| + 2 per entry (env_len).
    * nil_len, eN, cvN_len, cvN_le, cvB_le, AllLe, allLe_of, vcL_le, env_len.
  CIC dependence: none.
-/
import found.Pnp2998
namespace Found.Pnp2999
set_option autoImplicit false
open Found.Pnp2963 (V)
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Owf140 (enc_len)

theorem nil_len : (cV .nil).length = 2 := by
  show (Found.Pnp4.enc [] []).length = 2
  rw [enc_len]
  rfl

theorem eN (k : Nat) : 2 + 2 + 2 + (6 * k + 2) = 6 * (k + 1) + 2 := by lib_nat

theorem cvN_len : forall k : Nat, (cV (vcN k)).length = 6 * k + 2
  | 0 => nil_len
  | k + 1 => by
    show (Found.Pnp4.enc (cV .nil) (cV (vcN k))).length = 6 * (k + 1) + 2
    rw [enc_len, nil_len, cvN_len k, eN]

theorem cvN_le (k c : Nat) (h : k <= c) : (cV (vcN k)).length <= 6 * c + 2 := by
  rw [cvN_len]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left 6 h) 2

theorem cvB_le : forall b : Bool, (cV (vcB b)).length <= 8
  | false => by
    show (cV .nil).length <= 8
    rw [nil_len]
    exact Nat.le_of_ble_eq_true rfl
  | true => by
    show (Found.Pnp4.enc (cV .nil) (cV .nil)).length <= 8
    rw [enc_len, nil_len]
    exact Nat.le_refl _

/-- every entry has a code of length at most m. -/
def AllLe {A : Type} (f : A -> V) (m : Nat) : List A -> Prop
  | [] => True
  | a :: l => (cV (f a)).length <= m /\ AllLe f m l

theorem allLe_of {A : Type} (f : A -> V) (m : Nat) (h : forall a, (cV (f a)).length <= m) : forall l : List A, AllLe f m l
  | [] => True.intro
  | a :: l => ⟨h a, allLe_of f m h l⟩

/-- **the code length of a list.** -/
theorem vcL_le {A : Type} (f : A -> V) (m : Nat) : forall l : List A, AllLe f m l ->
    (cV (vcL f l)).length <= l.length * (m + m + 2) + 2
  | [], _ => by
    show (cV .nil).length <= 0 * (m + m + 2) + 2
    rw [nil_len, Nat.zero_mul]
    exact Nat.le_refl _
  | a :: l, h => by
    show (Found.Pnp4.enc (cV (f a)) (cV (vcL f l))).length <= (l.length + 1) * (m + m + 2) + 2
    rw [enc_len, ← Found.Pnp2976.e_step]
    exact Nat.le_trans (Found.Pnp2976.e_enc _ _ _ _ h.1 (vcL_le f m l h.2)) (Nat.le_of_eq (Nat.add_assoc _ _ _).symm)

theorem env_len {G : List Ty} {t : Ty} (a : Ty.D t) (r : Env G) :
    (cV (envCode (Env.cons a r))).length = (cV (vc t a)).length + (cV (vc t a)).length + 2 + (cV (envCode r)).length := by
  show (Found.Pnp4.enc (cV (vc t a)) (cV (envCode r))).length = _
  rw [enc_len]

end Found.Pnp2999

#print axioms Found.Pnp2999.nil_len
#print axioms Found.Pnp2999.eN
#print axioms Found.Pnp2999.cvN_len
#print axioms Found.Pnp2999.cvN_le
#print axioms Found.Pnp2999.cvB_le
#print axioms Found.Pnp2999.allLe_of
#print axioms Found.Pnp2999.vcL_le
#print axioms Found.Pnp2999.env_len
