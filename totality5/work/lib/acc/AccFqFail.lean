/-
  lib/acc/AccFqFail.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3, short seeds): one OR test with a
  short seed fails rarely. For a 0/1 vector b with some entry true and the field seed pair (x, y), the MOD p test on
  the dot product of b with vecA x y fails only when Tr(y g_b(x)) = 0 (AccFqVec.fail_trace), and g_b is the nonzero
  polynomial with coefficients b of length at most |b|, so AccSmallBias gives
      #{(x, y) ∈ els² : test fails} + |els| ≤ |b| · |els| + |els| · p^e.
    cl, gA_ev, ev_trim'           coefficient list of b, g_b(x) = ev cl x, ev ∘ trim = ev
    len_trim, cf_one, trim_ne     |trim l| ≤ |l|, nonzero when some b_j is true
    filt_mono, sumS_mono          monotone counting
    short_fail                    the failure count above
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccFqVec
import lib.ResCoprimeDemo

namespace LibAccFqFail
open DetChain LibRing LibPoly LibPolyNorm LibPolyCRing LibPolyEv LibSylvRes LibDist LibAccSmallBias LibAccFqVec
  LibAccRSCount LibAccFermatInd LibASFrob

variable {R : Type} [DecidableEq R] (K : CRing R)

/-- the coefficient list of a 0/1 vector. -/
def cl : List Bool → List R
  | [] => []
  | b :: bs => cond b K.one K.zero :: cl bs

omit [DecidableEq R] in
theorem gA_ev (x : R) : ∀ (bs : List Bool) (i : Nat), gA K x i bs = K.mul (pw K x i) (ev K (cl K bs) x)
  | [], _ => by show K.zero = K.mul (pw K x _) K.zero; lib_ring
  | b :: bs, i => by
    show K.add (cond b (pw K x i) K.zero) (gA K x (i + 1) bs) =
      K.mul (pw K x i) (K.add (cond b K.one K.zero) (K.mul x (ev K (cl K bs) x)))
    rw [gA_ev x bs (i + 1)]
    show K.add (cond b (pw K x i) K.zero) (K.mul (K.mul (pw K x i) x) (ev K (cl K bs) x)) = _
    generalize pw K x i = u; generalize ev K (cl K bs) x = w
    cases b with
    | true =>
      show K.add u (K.mul (K.mul u x) w) = K.mul u (K.add K.one (K.mul x w)); lib_ring
    | false =>
      show K.add K.zero (K.mul (K.mul u x) w) = K.mul u (K.add K.zero (K.mul x w)); lib_ring

theorem ev_trim' (x : R) (l : List R) : ev K (trim K l) x = ev K l x :=
  LibResCoprimeDemo.ev_ceq K _ _ (fun T => cf_trim K l T) x

omit [DecidableEq R] in
theorem len_trimC (c : R) : ∀ d : Decidable (c = K.zero), (trimC K c d).length ≤ 1
  | isTrue _ => Nat.zero_le 1
  | isFalse _ => Nat.le_refl 1

theorem len_trim : ∀ l : List R, (trim K l).length ≤ l.length
  | [] => Nat.le_refl 0
  | c :: l => by
    have ih := len_trim l
    cases h : trim K l with
    | nil => rw [trim_cons_nil K c l h]; exact Nat.le_trans (len_trimC K c _) (Nat.succ_le_succ (Nat.zero_le _))
    | cons t ts =>
      rw [trim_cons_cons K c t l ts h]
      rw [h] at ih
      exact Nat.succ_le_succ ih

omit [DecidableEq R] in
theorem len_cl : ∀ bs : List Bool, (cl K bs).length = bs.length
  | [] => rfl
  | _ :: bs => by show (cl K bs).length + 1 = bs.length + 1; rw [len_cl bs]

omit [DecidableEq R] in
theorem cf_one : ∀ bs : List Bool, true ∈ bs → ∃ j, cf K (cl K bs) j = K.one
  | _ :: _, .head _ => ⟨0, rfl⟩
  | _ :: bs, .tail _ h => match cf_one bs h with
    | ⟨j, hj⟩ => ⟨j + 1, hj⟩

theorem trim_ne (h10 : K.one ≠ K.zero) (bs : List Bool) (hb : true ∈ bs) : trim K (cl K bs) ≠ [] := fun h0 =>
  match cf_one K bs hb with
  | ⟨j, hj⟩ => by
    have e := cf_trim K (cl K bs) j
    rw [h0, hj] at e
    exact h10 e.symm

/-- the polynomial g_b in normal form. -/
def gP (bs : List Bool) : Pt K := ⟨trim K (cl K bs), trim_idem K _⟩

theorem filt_mono {A : Type} {p q : A → Bool} (h : ∀ a, p a = true → q a = true) :
    ∀ l : List A, (filt p l).length ≤ (filt q l).length
  | [] => Nat.le_refl 0
  | a :: l => by
    have ih := filt_mono h l
    show (cond (p a) (a :: filt p l) (filt p l)).length ≤ (cond (q a) (a :: filt q l) (filt q l)).length
    cases hp : p a with
    | true => rw [h a hp]; exact Nat.succ_le_succ ih
    | false =>
      cases q a with
      | true => exact Nat.le_succ_of_le ih
      | false => exact ih

theorem sumS_mono {A : Type} {S T : A → Nat} (h : ∀ a, S a ≤ T a) : ∀ l : List A, sumS S l ≤ sumS T l
  | [] => Nat.le_refl 0
  | a :: l => Nat.add_le_add (h a) (sumS_mono h l)

/-- the MOD p test with the short seed (x, y) fails. -/
def failB (k E : Nat) (bs : List Bool) (x y : R) : Bool := !modB (k + 1) (dotB bs (vecA K k E x y 0 bs.length))

section
variable (k : Nat) (hp : LibZp.Prime1 k) (hc : castN K (k + 1) = K.zero) (hK : NoZD K) (h10 : K.one ≠ K.zero)

include hp hc hK h10 in
/-- **One OR test with a short seed fails rarely.** -/
theorem short_fail (k' : Nat) (hk : k = k' + 1) (e : Nat) (hF : ∀ a : R, pw K a ((k + 1) ^ (e + 1)) = a)
    (bs : List Bool) (hb : true ∈ bs) (els : List R) (hd : Dist els) :
    sumS (fun x => (filt (failB K k (e + 1) bs x) els).length) els + els.length ≤
      bs.length * els.length + els.length * (k + 1) ^ e := by
  have hf : gP K bs ≠ (polyR K).zero := fun h => trim_ne K h10 bs hb (congrArg Subtype.val h)
  have hs := small_bias K k hp hc hK h10 k' hk e (gP K bs) hf els hd
  have hmono : sumS (fun x => (filt (failB K k (e + 1) bs x) els).length) els ≤
      sumS (fun x => (filt (trZ K k e (evP K x (gP K bs))) els).length) els :=
    sumS_mono (fun x => filt_mono (fun y hy => by
      have hm : modB (k + 1) (dotB bs (vecA K k (e + 1) x y 0 bs.length)) = false := by
        revert hy; unfold failB; cases modB (k + 1) (dotB bs (vecA K k (e + 1) x y 0 bs.length)) with
        | false => intro _; rfl
        | true => intro h; exact Bool.noConfusion h
      have ht := fail_trace K k hp hc hK h10 (e + 1) hF x y bs hm
      have ez : gA K x 0 bs = evP K x (gP K bs) := by
        rw [gA_ev]
        show K.mul (pw K x 0) (ev K (cl K bs) x) = ev K (trim K (cl K bs)) x
        rw [ev_trim']
        show K.mul K.one (ev K (cl K bs) x) = ev K (cl K bs) x
        generalize ev K (cl K bs) x = w; lib_ring
      rw [ez] at ht
      exact decide_eq_true ht) els) els
  have hlen : (gP K bs).1.length ≤ bs.length := by
    show (trim K (cl K bs)).length ≤ bs.length
    rw [← len_cl K bs]; exact len_trim K _
  exact Nat.le_trans (Nat.add_le_add_right hmono _)
    (Nat.le_trans hs (Nat.add_le_add_right (Nat.mul_le_mul_right _ hlen) _))

end

end LibAccFqFail

#print axioms LibAccFqFail.gA_ev
#print axioms LibAccFqFail.ev_trim'
#print axioms LibAccFqFail.len_trimC
#print axioms LibAccFqFail.len_trim
#print axioms LibAccFqFail.len_cl
#print axioms LibAccFqFail.cf_one
#print axioms LibAccFqFail.trim_ne
#print axioms LibAccFqFail.filt_mono
#print axioms LibAccFqFail.sumS_mono
#print axioms LibAccFqFail.short_fail
