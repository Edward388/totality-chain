/-
  lib/acc/AccDnfCount.lean — T46 shared library, P vs NP cell 5' (S5, GoodW, item (c) depth-restricted counting; PNP_MAG
  15:24): depth-2 formulas already realize every truth table at code length about 4q²·2^q, so a depth-d bound on the
  number of tables of code length ≤ W is at most a factor ~q²·log(q+M+6) below (q+M+6)^W in the exponent.
  term a = AND of the literals fixing the first |a| variables to the bits of a; dnf P = OR of term a over a ∈ P.
    ev_term, pt_self, pt_eq       term a is true exactly at the points agreeing with a (on its length)
    dnf_sep                       a ∈ P, a ∉ P', points of P' of the same length: dnf P and dnf P' differ at asgP a
    sz_dnf, lv_dnf, len_dnf       size, leaves and code length: |encAP (dnf P) []| + 1 ≤ (q+5)·2·(|P|·(2q+1) + 1)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccEncLenA
import lib.acc.AccMcsp

namespace LibAccDnfCount
open Found.Pnp815 LibAccAFCode LibAccModelTr LibAccRestrict LibAccLayerC LibAccToLC LibAccEncLenA LibAccTabP LibAccMcsp

def lit (i : Nat) : Bool → AF
  | true => .var i
  | false => .neg (.var i)

def termL : List Bool → Nat → AFL
  | [], _ => .nil
  | b :: a, i => .cons (lit i b) (termL a (i + 1))

def term (a : List Bool) : AF := .andG (termL a 0)

def dnfL : List (List Bool) → AFL
  | [] => .nil
  | a :: P => .cons (term a) (dnfL P)

def dnf (P : List (List Bool)) : AF := .orG (dnfL P)

/-- x agrees with a from position i on. -/
def eqPt (x : Nat → Bool) : List Bool → Nat → Bool
  | [], _ => true
  | b :: a, i => eqB (x i) b && eqPt x a (i + 1)

theorem ev_lit (x : Nat → Bool) (i : Nat) : ∀ b, evA x (lit i b) = eqB (x i) b
  | true => by show x i = eqB (x i) true; cases x i <;> rfl
  | false => by show (!x i) = eqB (x i) false; cases x i <;> rfl

theorem ev_termL (x : Nat → Bool) : ∀ a i, allA x (termL a i) = eqPt x a i
  | [], _ => rfl
  | b :: a, i => by
    show (evA x (lit i b) && allA x (termL a (i + 1))) = (eqB (x i) b && eqPt x a (i + 1))
    rw [ev_lit, ev_termL x a (i + 1)]

theorem ev_term (x : Nat → Bool) (a : List Bool) : evA x (term a) = eqPt x a 0 := ev_termL x a 0

theorem pt_self_gen : ∀ (a : List Bool) (x : Nat → Bool) (i : Nat), (∀ j, x (i + j) = asgP a j) → eqPt x a i = true
  | [], _, _, _ => rfl
  | b :: a, x, i, h => by
    show (eqB (x i) b && eqPt x a (i + 1)) = true
    have h0 : x i = b := h 0
    rw [h0, eqB_refl, pt_self_gen a x (i + 1) (fun j => by
      have e : i + 1 + j = i + (j + 1) := by lib_nat
      rw [e]; exact h (j + 1))]
    rfl

theorem pt_self (a : List Bool) : eqPt (asgP a) a 0 = true :=
  pt_self_gen a (asgP a) 0 (fun j => congrArg (asgP a) (Nat.zero_add j))

theorem pt_eq_gen : ∀ (a c : List Bool) (x : Nat → Bool) (i : Nat), (∀ j, x (i + j) = asgP a j) →
    c.length = a.length → eqPt x c i = true → c = a
  | [], [], _, _, _, _, _ => rfl
  | [], _ :: _, _, _, _, h, _ => Nat.noConfusion h
  | _ :: _, [], _, _, _, h, _ => Nat.noConfusion h
  | b :: a, d :: c, x, i, hx, hl, h => by
    have h' : (eqB (x i) d && eqPt x c (i + 1)) = true := h
    have h0 : x i = b := hx 0
    rw [h0] at h'
    cases hb : eqB b d with
    | false => rw [hb] at h'; exact nomatch h'
    | true =>
      rw [hb] at h'
      rw [eqB_iff b d hb, pt_eq_gen a c x (i + 1) (fun j => by
        have e : i + 1 + j = i + (j + 1) := by lib_nat
        rw [e]; exact hx (j + 1)) (Nat.succ.inj hl) h']

theorem pt_eq (a c : List Bool) (hl : c.length = a.length) (h : eqPt (asgP a) c 0 = true) : c = a :=
  pt_eq_gen a c (asgP a) 0 (fun j => congrArg (asgP a) (Nat.zero_add j)) hl h

theorem ev_dnfL (x : Nat → Bool) : ∀ P, anyA x (dnfL P) = anyL (fun a => eqPt x a 0) P
  | [] => rfl
  | a :: P => by show (evA x (term a) || anyA x (dnfL P)) = (eqPt x a 0 || anyL (fun a => eqPt x a 0) P); rw [ev_term, ev_dnfL x P]

def AllLen (q : Nat) : List (List Bool) → Prop
  | [] => True
  | a :: P => a.length = q ∧ AllLen q P

theorem not_hit (a : List Bool) : ∀ P, AllLen a.length P → ¬ Mem a P → anyL (fun c => eqPt (asgP a) c 0) P = false
  | [], _, _ => rfl
  | c :: P, hl, hm => by
    show (eqPt (asgP a) c 0 || anyL (fun c => eqPt (asgP a) c 0) P) = false
    cases hc : eqPt (asgP a) c 0 with
    | true => exact absurd (Or.inl (pt_eq a c hl.1 hc).symm) hm
    | false => exact not_hit a P hl.2 (fun h => hm (Or.inr h))

/-- **Distinct point sets give distinct depth-2 formulas' functions.** -/
theorem dnf_sep (a : List Bool) (P P' : List (List Bool)) (hP : Mem a P) (hP' : ¬ Mem a P')
    (hl : AllLen a.length P') : evA (asgP a) (dnf P) = true ∧ evA (asgP a) (dnf P') = false := by
  constructor
  · show anyA (asgP a) (dnfL P) = true
    rw [ev_dnfL]; exact any_of (fun c => eqPt (asgP a) c 0) a (pt_self a) P hP
  · show anyA (asgP a) (dnfL P') = false
    rw [ev_dnfL]; exact not_hit a P' hl hP'

theorem var_termL (q : Nat) : ∀ (a : List Bool) (i : Nat), i + a.length ≤ q → VarBL q (termL a i)
  | [], _, _ => trivial
  | b :: a, i, h => by
    have h1 : i < q := Nat.le_trans (Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le a.length)) i) h
    have h2 : i + 1 + a.length ≤ q := Nat.le_trans (Nat.le_of_eq (by show i + 1 + a.length = i + (a.length + 1); lib_nat)) h
    refine ⟨?_, var_termL q a (i + 1) h2⟩
    cases b with
    | true => exact h1
    | false => exact h1

theorem var_dnfL (q : Nat) : ∀ P, AllLen q P → VarBL q (dnfL P)
  | [], _ => trivial
  | a :: P, h => ⟨var_termL q a 0 (Nat.le_of_eq ((Nat.zero_add _).trans h.1)), var_dnfL q P h.2⟩

theorem mod_termL : ∀ (a : List Bool) (i : Nat), ModLeL 0 (termL a i)
  | [], _ => trivial
  | b :: a, i => ⟨by cases b with | true => exact trivial | false => exact trivial, mod_termL a (i + 1)⟩

theorem mod_dnfL : ∀ P, ModLeL 0 (dnfL P)
  | [] => trivial
  | a :: P => ⟨mod_termL a 0, mod_dnfL P⟩

theorem sz_termL : ∀ (a : List Bool) (i : Nat), szL (termL a i) + lvL (termL a i) ≤ 2 * a.length
  | [], _ => Nat.le_refl 0
  | b :: a, i => by
    have h := sz_termL a (i + 1)
    show szA (lit i b) + szL (termL a (i + 1)) + (lvA (lit i b) + lvL (termL a (i + 1))) ≤ 2 * (a.length + 1)
    have hb : szA (lit i b) + lvA (lit i b) ≤ 2 := by
      cases b with
      | true => exact Nat.le_succ 1
      | false => exact Nat.le_refl 2
    generalize szA (lit i b) = u at hb; generalize lvA (lit i b) = v at hb
    generalize szL (termL a (i + 1)) = w at h; generalize lvL (termL a (i + 1)) = t at h
    have e : u + w + (v + t) = (u + v) + (w + t) := by lib_nat
    rw [e]
    exact Nat.le_trans (Nat.add_le_add hb h) (Nat.le_of_eq (by lib_nat))

theorem sz_dnfL (q : Nat) : ∀ P, AllLen q P → szL (dnfL P) + lvL (dnfL P) ≤ P.length * (2 * q + 1)
  | [], _ => Nat.zero_le _
  | a :: P, h => by
    have h1 := sz_termL a 0
    rw [h.1] at h1
    have h2 := sz_dnfL q P h.2
    show szL (termL a 0) + 1 + szL (dnfL P) + (lvL (termL a 0) + lvL (dnfL P)) ≤ (P.length + 1) * (2 * q + 1)
    generalize szL (termL a 0) = u at h1; generalize lvL (termL a 0) = v at h1
    generalize szL (dnfL P) = w at h2; generalize lvL (dnfL P) = t at h2
    have e : u + 1 + w + (v + t) = (u + v + 1) + (w + t) := by lib_nat
    rw [e]
    exact Nat.le_trans (Nat.add_le_add (Nat.succ_le_succ h1) h2) (Nat.le_of_eq (by generalize P.length = m; lib_nat))

/-- **Code length of the depth-2 formula**: |encAP (dnf P) []| + 1 ≤ (q+5)·2·(|P|(2q+1) + 1). -/
theorem len_dnf (q : Nat) (P : List (List Bool)) (h : AllLen q P) :
    (encAP (dnf P) []).length + 1 ≤ (q + 5) * (2 * (P.length * (2 * q + 1) + 1)) := by
  have h1 := len_encAP q 0 (q + 5) (Nat.le_of_eq (by lib_nat)) (dnf P) (var_dnfL q P h) (mod_dnfL P) []
  have h2 := mz_sz (dnf P)
  have h3 : szA (dnf P) + lvA (dnf P) ≤ P.length * (2 * q + 1) + 1 := by
    show szL (dnfL P) + 1 + lvL (dnfL P) ≤ _
    have := sz_dnfL q P h
    generalize szL (dnfL P) = u at this; generalize lvL (dnfL P) = v at this
    exact Nat.le_trans (Nat.le_of_eq (by lib_nat)) (Nat.add_le_add_right this 1)
  refine Nat.le_trans h1 ?_
  show 0 + (q + 5) * (mzP (dnf P) + 1) ≤ _
  rw [Nat.zero_add]
  exact Nat.mul_le_mul_left _ (Nat.le_trans h2 (Nat.mul_le_mul_left 2 h3))

end LibAccDnfCount

#print axioms LibAccDnfCount.ev_lit
#print axioms LibAccDnfCount.ev_termL
#print axioms LibAccDnfCount.ev_term
#print axioms LibAccDnfCount.pt_self_gen
#print axioms LibAccDnfCount.pt_self
#print axioms LibAccDnfCount.pt_eq_gen
#print axioms LibAccDnfCount.pt_eq
#print axioms LibAccDnfCount.ev_dnfL
#print axioms LibAccDnfCount.not_hit
#print axioms LibAccDnfCount.dnf_sep
#print axioms LibAccDnfCount.var_termL
#print axioms LibAccDnfCount.var_dnfL
#print axioms LibAccDnfCount.mod_termL
#print axioms LibAccDnfCount.mod_dnfL
#print axioms LibAccDnfCount.sz_termL
#print axioms LibAccDnfCount.sz_dnfL
#print axioms LibAccDnfCount.len_dnf
