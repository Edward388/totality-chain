/-
  T330 piece 2541. found/Pnp2541 -- chain 6-7, RedPP step 5d: one CNF for the OR of several CNFs.
  The witness length of an NP_RM language varies up to a polynomial bound, so the reduction needs the OR of the
  instances wl for l = 0 .. B. Instead of an OR of circuits, the instances go into one CNF: block j uses the tags
  4j .. 4j + 3 (renF), every clause of block j gets the guard literal "not s_j" (s_j = variable (t, j)), and one
  clause asks for some s_j (sel). If every block uses tags below 4 and 4 |Fs| <= t, the CNF orF t Fs is satisfiable
  exactly when some block is (or_sat): a satisfying assignment picks a selected block and reads it through the tag
  shift (cnf_ren); conversely the assignment asel selects block i and carries its satisfying assignment, and the
  guards of the other blocks hold since their selectors are false.
    * guard, gl, sel, orF, nthF, cl_guard, cnf_guard, GL, gl_iff, sel_iff, gl_pick, beqN', beqN'_self, beqN'_eq,
      beqN'_lt, beqN'_lt2, add_sub', asel, asel_shift, gl_asel, or_sat.
  CIC dependence: none.
-/
import found.Pnp2531
import found.Pnp2529
import lib.Semi
namespace Found.Pnp2541
set_option autoImplicit false
open LibAccCoEdCnf (Lit litT clT cnfT)
open Found.Pnp2527 (cnfT_app band_t)
open Found.Pnp2529 (CnfP cnfP_agree)
open Found.Pnp2531 (renF cnf_ren)

/-- Prefix every clause with the literal "not s_j". -/
def guard (t j : Nat) : List (List Lit) -> List (List Lit)
  | [] => []
  | c :: f => ((false, (t, j)) :: c) :: guard t j f

def gl (t : Nat) : Nat -> List (List (List Lit)) -> List (List Lit)
  | _, [] => []
  | j, f :: Fs => guard t j (renF (4 * j) f) ++ gl t (j + 1) Fs

def sel (t : Nat) : Nat -> Nat -> List Lit
  | _, 0 => []
  | j, m + 1 => (true, (t, j)) :: sel t (j + 1) m

/-- The OR of the CNFs Fs, with selector variables of tag t. -/
def orF (t : Nat) (Fs : List (List (List Lit))) : List (List Lit) := sel t 0 Fs.length :: gl t 0 Fs

def nthF : List (List (List Lit)) -> Nat -> List (List Lit)
  | [], _ => []
  | f :: _, 0 => f
  | _ :: Fs, p + 1 => nthF Fs p

theorem cl_guard (a : Prod Nat Nat -> Bool) (t j : Nat) (c : List Lit) :
    clT a ((false, (t, j)) :: c) = (!(a (t, j)) || clT a c) := rfl

theorem cnf_guard (a : Prod Nat Nat -> Bool) (t j : Nat) : forall f : List (List Lit),
    cnfT a (guard t j f) = true <-> (a (t, j) = true -> cnfT a f = true)
  | [] => ⟨fun _ _ => rfl, fun _ => rfl⟩
  | c :: f => by
    show ((!(a (t, j)) || clT a c) && cnfT a (guard t j f)) = true <-> (a (t, j) = true -> (clT a c && cnfT a f) = true)
    have ih := cnf_guard a t j f
    cases e : a (t, j) with
    | false =>
      show (true && cnfT a (guard t j f)) = true <-> (false = true -> _)
      exact ⟨fun _ h => Bool.noConfusion h, fun _ => ih.2 (fun h => by rw [e] at h; cases h)⟩
    | true =>
      show (clT a c && cnfT a (guard t j f)) = true <-> (true = true -> (clT a c && cnfT a f) = true)
      rw [e] at ih
      constructor
      · intro h _
        have hb := band_t _ _ h
        rw [hb.1, ih.1 hb.2 rfl]; rfl
      · intro h
        have hb := band_t _ _ (h rfl)
        rw [hb.1, ih.2 (fun _ => hb.2)]; rfl

def GL (a : Prod Nat Nat -> Bool) (t : Nat) : Nat -> List (List (List Lit)) -> Prop
  | _, [] => True
  | j, f :: Fs => (a (t, j) = true -> cnfT (fun v => a (v.1 + 4 * j, v.2)) f = true) /\ GL a t (j + 1) Fs

theorem gl_iff (a : Prod Nat Nat -> Bool) (t : Nat) : forall (Fs : List (List (List Lit))) (j : Nat),
    cnfT a (gl t j Fs) = true <-> GL a t j Fs
  | [], _ => ⟨fun _ => trivial, fun _ => rfl⟩
  | f :: Fs, j => by
    show cnfT a (guard t j (renF (4 * j) f) ++ gl t (j + 1) Fs) = true <-> GL a t j (f :: Fs)
    rw [cnfT_app]
    have g := cnf_guard a t j (renF (4 * j) f)
    rw [cnf_ren] at g
    have ih := gl_iff a t Fs (j + 1)
    constructor
    · intro h
      have hb := band_t _ _ h
      exact ⟨g.1 hb.1, ih.1 hb.2⟩
    · intro h
      rw [g.2 h.1, ih.2 h.2]; rfl

theorem sel_iff (a : Prod Nat Nat -> Bool) (t : Nat) : forall (m j : Nat),
    clT a (sel t j m) = true <-> Exists fun p => p < m /\ a (t, j + p) = true
  | 0, _ => ⟨fun h => Bool.noConfusion h, fun ⟨_, hp, _⟩ => absurd hp (Nat.not_succ_le_zero _)⟩
  | m + 1, j => by
    show (litT a (true, (t, j)) || clT a (sel t (j + 1) m)) = true <-> _
    have ih := sel_iff a t m (j + 1)
    constructor
    · intro h
      cases e : a (t, j) with
      | true => exact ⟨0, Nat.zero_lt_succ m, e⟩
      | false =>
        have h' : clT a (sel t (j + 1) m) = true := by
          have q : litT a (true, (t, j)) = false := e
          rw [q] at h; exact h
        have ⟨p, hp, hv⟩ := ih.1 h'
        refine ⟨p + 1, Nat.succ_lt_succ hp, ?_⟩
        rw [show j + 1 + p = j + (p + 1) by lib_nat] at hv
        exact hv
    · intro ⟨p, hp, hv⟩
      cases p with
      | zero =>
        have q : litT a (true, (t, j)) = true := hv
        rw [q]; rfl
      | succ p =>
        have hv' : a (t, j + 1 + p) = true := by rw [show j + 1 + p = j + (p + 1) by lib_nat]; exact hv
        rw [ih.2 ⟨p, Nat.lt_of_succ_lt_succ hp, hv'⟩]
        cases litT a (true, (t, j)) <;> rfl

theorem gl_pick (a : Prod Nat Nat -> Bool) (t : Nat) : forall (Fs : List (List (List Lit))) (j p : Nat),
    GL a t j Fs -> p < Fs.length -> a (t, j + p) = true ->
    cnfT (fun v => a (v.1 + 4 * (j + p), v.2)) (nthF Fs p) = true
  | [], _, _, _, hp, _ => absurd hp (Nat.not_succ_le_zero _)
  | _ :: _, j, 0, h, _, hv => h.1 hv
  | _ :: Fs, j, p + 1, h, hp, hv => by
    have e : j + (p + 1) = j + 1 + p := by rw [Nat.add_right_comm, Nat.add_assoc]
    rw [e] at hv ⊢
    exact gl_pick a t Fs (j + 1) p h.2 (Nat.lt_of_succ_lt_succ hp) hv

def beqN' : Nat -> Nat -> Bool
  | 0, 0 => true
  | 0, _ + 1 => false
  | _ + 1, 0 => false
  | a + 1, b + 1 => beqN' a b

theorem beqN'_self : forall a : Nat, beqN' a a = true
  | 0 => rfl
  | a + 1 => beqN'_self a

theorem beqN'_eq : forall a b : Nat, beqN' a b = true -> a = b
  | 0, 0, _ => rfl
  | 0, _ + 1, h => Bool.noConfusion h
  | _ + 1, 0, h => Bool.noConfusion h
  | a + 1, b + 1, h => congrArg Nat.succ (beqN'_eq a b h)

theorem beqN'_lt : forall a b : Nat, a < b -> beqN' b a = false
  | 0, 0, h => absurd h (Nat.lt_irrefl 0)
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, h => absurd h (Nat.not_succ_le_zero _)
  | a + 1, b + 1, h => beqN'_lt a b (Nat.lt_of_succ_lt_succ h)

theorem beqN'_lt2 : forall a b : Nat, a < b -> beqN' a b = false
  | 0, 0, h => absurd h (Nat.lt_irrefl 0)
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, h => absurd h (Nat.not_succ_le_zero _)
  | a + 1, b + 1, h => beqN'_lt2 a b (Nat.lt_of_succ_lt_succ h)

theorem add_sub' : forall a b : Nat, (a + b) - b = a
  | a, 0 => rfl
  | a, b + 1 => by rw [Nat.add_succ, Nat.succ_sub_succ]; exact add_sub' a b

/-- Select block i and carry b on its tags. -/
def asel (t i : Nat) (b : Prod Nat Nat -> Bool) (v : Prod Nat Nat) : Bool :=
  cond (beqN' v.1 t) (beqN' v.2 i) (b (v.1 - 4 * i, v.2))

theorem asel_shift (t i : Nat) (b : Prod Nat Nat -> Bool) (v : Prod Nat Nat) (h : v.1 + 4 * i < t) :
    asel t i b (v.1 + 4 * i, v.2) = b v := by
  show cond (beqN' (v.1 + 4 * i) t) (beqN' v.2 i) (b ((v.1 + 4 * i) - 4 * i, v.2)) = b v
  rw [beqN'_lt2 _ _ h, add_sub']; rfl

theorem gl_asel (t i : Nat) (b : Prod Nat Nat -> Bool) : forall (Fs : List (List (List Lit))) (j : Nat),
    (forall p, p < Fs.length -> CnfP (fun v => v.1 < 4) (nthF Fs p)) -> 4 * (j + Fs.length) <= t ->
    (j <= i -> i < j + Fs.length -> cnfT b (nthF Fs (i - j)) = true) -> GL (asel t i b) t j Fs
  | [], _, _, _, _ => trivial
  | f :: Fs, j, ht, hT, hb => by
    refine ⟨fun hs => ?_, gl_asel t i b Fs (j + 1) (fun p hp => ht (p + 1) (Nat.succ_lt_succ hp))
      (by rw [Nat.add_assoc, Nat.add_comm 1]; exact hT) (fun h1 h2 => ?_)⟩
    · have hji : j = i := (beqN'_eq _ _ (show beqN' j i = true from by
        have q : cond (beqN' t t) (beqN' j i) _ = true := hs
        rw [beqN'_self] at q; exact q))
      have hf : cnfT b f = true := by
        have q := hb (Nat.le_of_eq hji) (by rw [← hji]; exact Nat.lt_add_of_pos_right (Nat.zero_lt_succ _))
        rw [← hji, Nat.sub_self] at q; exact q
      rw [← hf, hji]
      apply cnfP_agree (P := fun v => v.1 < 4) _ f (ht 0 (Nat.zero_lt_succ _))
      intro v hv
      apply asel_shift
      rw [hji] at hT
      have t1 : v.1 + 4 * i < 4 + 4 * i := Nat.add_lt_add_right hv _
      have t2 : 4 + 4 * i <= 4 * (i + (Fs.length + 1)) := by
        rw [show 4 * (i + (Fs.length + 1)) = (4 + 4 * i) + 4 * Fs.length by lib_nat]; exact Nat.le_add_right _ _
      have hj' : 4 * (i + (f :: Fs).length) = 4 * (i + (Fs.length + 1)) := rfl
      exact Nat.lt_of_lt_of_le t1 (Nat.le_trans t2 (hj' ▸ hT))
    · have q := hb (Nat.le_of_succ_le h1) (by show i < j + (Fs.length + 1); rw [show j + (Fs.length + 1) = j + 1 + Fs.length by lib_nat]; exact h2)
      have e : i - j = (i - (j + 1)) + 1 := by
        have ⟨r, hr⟩ := Nat.le.dest h1
        rw [← hr, show j + 1 + r = (r + 1) + j by lib_nat, add_sub', show r + 1 + j = r + (j + 1) by lib_nat, add_sub']
      rw [e] at q; exact q

/-- **The OR gadget: orF t Fs is satisfiable exactly when some block is.** -/
theorem or_sat (t : Nat) (Fs : List (List (List Lit)))
    (ht : forall p, p < Fs.length -> CnfP (fun v => v.1 < 4) (nthF Fs p)) (hT : 4 * Fs.length <= t) :
    (Exists fun a : Prod Nat Nat -> Bool => cnfT a (orF t Fs) = true) <->
    Exists fun p => p < Fs.length /\ Exists fun b : Prod Nat Nat -> Bool => cnfT b (nthF Fs p) = true := by
  constructor
  · intro ⟨a, h⟩
    have hb := band_t _ _ h
    have ⟨p, hp, hv⟩ := (sel_iff a t Fs.length 0).1 hb.1
    have g := (gl_iff a t Fs 0).1 hb.2
    exact ⟨p, hp, _, gl_pick a t Fs 0 p g hp hv⟩
  · intro ⟨p, hp, b, hb⟩
    refine ⟨asel t p b, ?_⟩
    show (clT (asel t p b) (sel t 0 Fs.length) && cnfT (asel t p b) (gl t 0 Fs)) = true
    rw [(sel_iff _ t Fs.length 0).2 ⟨p, hp, by
        show cond (beqN' t t) (beqN' (0 + p) p) (b (t - 4 * p, 0 + p)) = true
        rw [beqN'_self, Nat.zero_add, beqN'_self]; rfl⟩,
      (gl_iff _ t Fs 0).2 (gl_asel t p b Fs 0 ht (by rw [Nat.zero_add]; exact hT)
        (fun _ _ => by rw [Nat.sub_zero]; exact hb))]
    rfl

end Found.Pnp2541

#print axioms Found.Pnp2541.cl_guard
#print axioms Found.Pnp2541.cnf_guard
#print axioms Found.Pnp2541.gl_iff
#print axioms Found.Pnp2541.sel_iff
#print axioms Found.Pnp2541.gl_pick
#print axioms Found.Pnp2541.beqN'_self
#print axioms Found.Pnp2541.beqN'_eq
#print axioms Found.Pnp2541.beqN'_lt
#print axioms Found.Pnp2541.beqN'_lt2
#print axioms Found.Pnp2541.add_sub'
#print axioms Found.Pnp2541.asel_shift
#print axioms Found.Pnp2541.gl_asel
#print axioms Found.Pnp2541.or_sat
