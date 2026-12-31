/-
  lib/acc/AccB2Inj.lean — T46 shared library, P vs NP cell 5' (round 703). **The b2 template uses every input bit
  once.** invr t lists the input bits of a template in order; if it is repetition-free the template is injective
  (inj_of_nd). For the b2 template tB = cst (hdr W) ++ tCnfB W (tmplB n) of AccB2Proj, invr tB = rng n (invr_tB), so
  tB is injective (inj_tB) and AccProjG3.nd_pj applies.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccProjG3
namespace LibAccB2Inj
set_option autoImplicit false
open LibAccBinCnf (TLit cst tLitB tClB tCnfB cLit)
open LibAccSig3Bin (hdr)
open LibAccNechCount (rng)
open LibAccB2Proj (tmplB)
open LibAccB2Cnf (ctr)
open LibAccTop6W (nd)
open LibAccProjG3 (getT pv Inj mem_app_or)
open LibAccMcsp (mapB)

theorem app_nil' {α : Type} : ∀ a : List α, a ++ [] = a
  | [] => rfl
  | x :: a => congrArg (x :: ·) (app_nil' a)

def invr : List (Bool ⊕ Nat) → List Nat
  | [] => []
  | a :: t => pv a ++ invr t

theorem app_assoc' {α : Type} : ∀ a b c : List α, (a ++ b) ++ c = a ++ (b ++ c)
  | [], _, _ => rfl
  | x :: a, b, c => congrArg (x :: ·) (app_assoc' a b c)

theorem invr_app : ∀ a b : List (Bool ⊕ Nat), invr (a ++ b) = invr a ++ invr b
  | [], _ => rfl
  | x :: a, b => by show pv x ++ invr (a ++ b) = (pv x ++ invr a) ++ invr b; rw [invr_app a b, app_assoc']

theorem invr_cst : ∀ l : List Bool, invr (cst l) = []
  | [] => rfl
  | _ :: l => invr_cst l

theorem invr_lit (W : Nat) (l : TLit) : invr (tLitB W l) = pv l.1 := by
  show pv l.1 ++ invr (cst _) = pv l.1
  rw [invr_cst, app_nil']

def sgn (W : Nat) : List TLit → List Nat
  | [] => []
  | l :: c => pv l.1 ++ sgn W c

theorem invr_cl (W : Nat) : ∀ c : List TLit, invr (tClB W c) = sgn W c
  | [] => rfl
  | l :: c => by
    show [] ++ invr (tLitB W l ++ tClB W c) = pv l.1 ++ sgn W c
    rw [invr_app, invr_lit, invr_cl W c]; rfl

def sgnF (W : Nat) : List (List TLit) → List Nat
  | [] => []
  | c :: f => sgn W c ++ sgnF W f

theorem invr_cnf (W : Nat) : ∀ f : List (List TLit), invr (tCnfB W f) = sgnF W f
  | [] => rfl
  | c :: f => by
    show [] ++ invr (tClB W c ++ tCnfB W f) = sgn W c ++ sgnF W f
    rw [invr_app, invr_cl, invr_cnf W f]; rfl

theorem sgnF_app (W : Nat) : ∀ f g : List (List TLit), sgnF W (f ++ g) = sgnF W f ++ sgnF W g
  | [], _ => rfl
  | c :: f, g => by show sgn W c ++ sgnF W (f ++ g) = (sgn W c ++ sgnF W f) ++ sgnF W g; rw [sgnF_app W f g, app_assoc']

theorem sgn_const (W : Nat) : ∀ c : List LibAccCoEdCnf.Lit, sgn W (mapB cLit c) = []
  | [] => rfl
  | _ :: c => sgn_const W c

theorem sgnF_const (W : Nat) : ∀ f : List (List LibAccCoEdCnf.Lit), sgnF W (mapB (mapB cLit) f) = []
  | [] => rfl
  | c :: f => by show sgn W (mapB cLit c) ++ sgnF W (mapB (mapB cLit) f) = []; rw [sgn_const, sgnF_const W f]; rfl

theorem sgnF_unit (W : Nat) : ∀ n, sgnF W (mapB (fun p => [((.inr p : Bool ⊕ Nat), (0, p))]) (rng n)) = rng n
  | 0 => rfl
  | n + 1 => by
    show [n] ++ [] ++ sgnF W (mapB (fun p => [((.inr p : Bool ⊕ Nat), (0, p))]) (rng n)) = n :: rng n
    rw [sgnF_unit W n]; rfl

theorem invr_tB (W n : Nat) : invr (cst (hdr W) ++ tCnfB W (tmplB n)) = rng n := by
  rw [invr_app, invr_cst, invr_cnf, tmplB, sgnF_app, sgnF_unit, sgnF_const, app_nil']; rfl

theorem rng_lt : ∀ n u, u ∈ rng n → u < n
  | 0, _, h => nomatch h
  | n + 1, u, h => by
    cases h with
    | head => exact Nat.lt_succ_self n
    | tail _ h2 => exact Nat.lt_succ_of_lt (rng_lt n u h2)

theorem nd_rng : ∀ n, nd (rng n)
  | 0 => trivial
  | n + 1 => ⟨fun u hu e => Nat.ne_of_lt (rng_lt n u hu) e, nd_rng n⟩

theorem mem_invr (p : Nat) : ∀ (t : List (Bool ⊕ Nat)) (j : Nat), getT t j = .inr p → p ∈ invr t
  | [], _, h => nomatch h
  | a :: t, 0, h => by
    show p ∈ pv a ++ invr t
    have ha : a = .inr p := h
    rw [ha]; exact List.Mem.head _
  | a :: t, j + 1, h => by
    show p ∈ pv a ++ invr t
    exact List.mem_append_right _ (mem_invr p t j h)

theorem nd_app_l : ∀ a b : List Nat, nd (a ++ b) → nd b
  | [], _, h => h
  | _ :: a, b, h => nd_app_l a b h.2

theorem inj_of_nd : ∀ t : List (Bool ⊕ Nat), nd (invr t) → Inj t
  | [], _ => fun _ _ _ h => nomatch h
  | a :: t, hn => by
    intro i j p hi hj
    have tail_nd : nd (invr t) := nd_app_l (pv a) (invr t) hn
    match i, j, hi, hj with
    | 0, 0, _, _ => rfl
    | 0, j + 1, hi, hj =>
      have ha : a = .inr p := hi
      have hn' : nd (p :: invr t) := by rw [ha] at hn; exact hn
      exact absurd rfl (hn'.1 p (mem_invr p t j hj))
    | i + 1, 0, hi, hj =>
      have ha : a = .inr p := hj
      have hn' : nd (p :: invr t) := by rw [ha] at hn; exact hn
      exact absurd rfl (hn'.1 p (mem_invr p t i hi))
    | i + 1, j + 1, hi, hj => exact congrArg (· + 1) (inj_of_nd t tail_nd i j p hi hj)

/-- **The b2 template is injective.** -/
theorem inj_tB (W n : Nat) : Inj (cst (hdr W) ++ tCnfB W (tmplB n)) :=
  inj_of_nd _ (by rw [invr_tB]; exact nd_rng n)

end LibAccB2Inj

#print axioms LibAccB2Inj.app_nil'
#print axioms LibAccB2Inj.invr
#print axioms LibAccB2Inj.app_assoc'
#print axioms LibAccB2Inj.invr_app
#print axioms LibAccB2Inj.invr_cst
#print axioms LibAccB2Inj.invr_lit
#print axioms LibAccB2Inj.sgn
#print axioms LibAccB2Inj.invr_cl
#print axioms LibAccB2Inj.sgnF
#print axioms LibAccB2Inj.invr_cnf
#print axioms LibAccB2Inj.sgnF_app
#print axioms LibAccB2Inj.sgn_const
#print axioms LibAccB2Inj.sgnF_const
#print axioms LibAccB2Inj.sgnF_unit
#print axioms LibAccB2Inj.invr_tB
#print axioms LibAccB2Inj.rng_lt
#print axioms LibAccB2Inj.nd_rng
#print axioms LibAccB2Inj.mem_invr
#print axioms LibAccB2Inj.nd_app_l
#print axioms LibAccB2Inj.inj_of_nd
#print axioms LibAccB2Inj.inj_tB
