/-
  lib/acc/AccMask.lean — T46 shared library, P vs NP cell 5' (round 595, Yu ladder Y5c). Supports as Boolean masks on
  [0, N), for the subspaces V_S of Yu's Lemma 6: all masks are listed (masks, masks_full: every mask agrees below N
  with a listed one); coordinate vectors of a mask (coordsM) span exactly the vectors vanishing off the mask
  (vanish_inSp, inSp_vanish); supports of lists vanishing off a mask are bounded by its count (suppL_le_cnt); the
  support mask of a vector has count scnt (cnt_supp).
    unitV, coordsM, cntM, setB, ext, masks, ext_mem, masks_full, anyNZ_coords, inSp_vanish, vanish_inSp, suppL_le_cnt,
    suppM, cnt_supp, vanish_supp
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccAvoid
namespace LibAccMask
set_option autoImplicit false
open DetChain
open LibAccThm5Lin (Fld scnt)
open LibAccVecSp (lcF InSp inSp_trans)
open LibAccMS (anyNZ suppL supp_span dz_of_zero)
open LibAccSqZero (beq_self')

variable {R : Type} {K : CRing R}

def unitV (K : CRing R) (j : Nat) : Nat → R := fun t => cond (Nat.beq t j) K.one K.zero

def coordsM (K : CRing R) (m : Nat → Bool) : Nat → List (Nat → R)
  | 0 => []
  | M + 1 => cond (m M) (unitV K M :: coordsM K m M) (coordsM K m M)

def cntM (m : Nat → Bool) : Nat → Nat
  | 0 => 0
  | M + 1 => cntM m M + cond (m M) 1 0

def setB (N : Nat) (b : Bool) (m : Nat → Bool) : Nat → Bool := fun j => cond (Nat.beq j N) b (m j)

def ext (N : Nat) : List (Nat → Bool) → List (Nat → Bool)
  | [] => []
  | m :: ms => setB N false m :: setB N true m :: ext N ms

def masks : Nat → List (Nat → Bool)
  | 0 => [fun _ => false]
  | N + 1 => ext N (masks N)

theorem ext_mem (N : Nat) (b : Bool) : ∀ (ms : List (Nat → Bool)) m, m ∈ ms → setB N b m ∈ ext N ms
  | [], _, h => nomatch h
  | m' :: ms, m, h => by
    cases h with
    | head =>
      cases b
      · exact List.Mem.head _
      · exact List.Mem.tail _ (List.Mem.head _)
    | tail _ h2 => exact List.Mem.tail _ (List.Mem.tail _ (ext_mem N b ms m h2))

theorem beq_false_of_lt {j N : Nat} (h : j < N) : Nat.beq j N = false := by
  cases e : Nat.beq j N
  · rfl
  · rw [Nat.eq_of_beq_eq_true e] at h; exact absurd h (Nat.lt_irrefl N)

/-- **Every mask is listed (below N).** -/
theorem masks_full : ∀ N (m : Nat → Bool), ∃ m', m' ∈ masks N ∧ ∀ j, j < N → m' j = m j
  | 0, _ => ⟨fun _ => false, List.Mem.head _, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  | N + 1, m => by
    obtain ⟨m', hm', he⟩ := masks_full N m
    refine ⟨setB N (m N) m', ext_mem N (m N) (masks N) m' hm', fun j hj => ?_⟩
    show cond (Nat.beq j N) (m N) (m' j) = m j
    match Nat.le.dest (Nat.le_of_lt_succ hj) with
    | ⟨0, hk⟩ => have e : j = N := hk; rw [e, beq_self']; rfl
    | ⟨k + 1, hk⟩ =>
      have hj' : j < N := Nat.le.intro ((Nat.succ_add j k).trans hk)
      rw [beq_false_of_lt hj']; exact he j hj'

theorem anyNZ_coords (F : Fld K) (m : Nat → Bool) (t : Nat) (ht : m t = false) :
    ∀ M, anyNZ F.dz (coordsM K m M) t = false
  | 0 => rfl
  | M + 1 => by
    show anyNZ F.dz (cond (m M) (unitV K M :: coordsM K m M) (coordsM K m M)) t = false
    cases e : m M
    · exact anyNZ_coords F m t ht M
    · show (!F.dz (cond (Nat.beq t M) K.one K.zero) || anyNZ F.dz (coordsM K m M) t) = false
      have hne : Nat.beq t M = false := by
        cases q : Nat.beq t M
        · rfl
        · rw [Nat.eq_of_beq_eq_true q, e] at ht; exact Bool.noConfusion ht
      rw [hne, anyNZ_coords F m t ht M]
      show (!F.dz K.zero || false) = false
      rw [F.dz_zero]; rfl

/-- Span elements of the coordinate vectors vanish off the mask. -/
theorem inSp_vanish (F : Fld K) (N : Nat) (m : Nat → Bool) (w : Nat → R) (hw : InSp K N (coordsM K m N) w) :
    ∀ t, t < N → m t = false → w t = K.zero :=
  fun t ht hm => supp_span F N _ t ht (anyNZ_coords F m t hm N) w hw

/-- Vectors vanishing off the mask lie in the span of its coordinate vectors. -/
theorem vanish_inSp (N : Nat) (m : Nat → Bool) (w : Nat → R) (hw : ∀ t, t < N → m t = false → w t = K.zero) :
    InSp K N (coordsM K m N) w := by
  have key : ∀ M, M ≤ N → InSp K N (coordsM K m M) (fun t => cond (Nat.blt t M) (w t) K.zero) := by
    intro M
    induction M with
    | zero => intro _; exact InSp.congr _ _ InSp.zero (fun t _ => rfl)
    | succ M ih =>
      intro hM
      have ih' := ih (Nat.le_of_succ_le hM)
      have hsub : ∀ u, InSp K N (coordsM K m M) u → InSp K N (coordsM K m (M + 1)) u := by
        intro u hu
        refine inSp_trans K N _ _ (fun v hv => ?_) u hu
        show InSp K N (cond (m M) (unitV K M :: coordsM K m M) (coordsM K m M)) v
        cases m M
        · exact InSp.gen v hv
        · exact InSp.gen v (List.Mem.tail _ hv)
      have step : ∀ t, cond (Nat.blt t (M + 1)) (w t) K.zero
          = K.add (cond (Nat.blt t M) (w t) K.zero) (K.mul (w M) (unitV K M t)) := by
        intro t
        show _ = K.add _ (K.mul (w M) (cond (Nat.beq t M) K.one K.zero))
        cases e1 : Nat.beq t M
        · have e2 : Nat.blt t (M + 1) = Nat.blt t M := by
            cases q1 : Nat.blt t M
            · cases q2 : Nat.blt t (M + 1)
              · rfl
              · exfalso
                have h1 : t < M + 1 := Nat.le_of_ble_eq_true q2
                match Nat.le.dest (Nat.le_of_lt_succ h1) with
                | ⟨0, hk⟩ => have e : t = M := hk; rw [e, beq_self'] at e1; exact Bool.noConfusion e1
                | ⟨k + 1, hk⟩ =>
                  have h2 : t < M := Nat.le.intro ((Nat.succ_add t k).trans hk)
                  have h3 : Nat.blt t M = true := Nat.ble_eq_true_of_le h2
                  rw [q1] at h3; exact Bool.noConfusion h3
            · have h1 : t < M := Nat.le_of_ble_eq_true q1
              exact Nat.ble_eq_true_of_le (Nat.lt_succ_of_lt h1)
          rw [e2]; show _ = K.add _ (K.mul (w M) K.zero); lib_ring
        · have et : t = M := Nat.eq_of_beq_eq_true e1
          rw [et]
          have b1 : Nat.blt M (M + 1) = true := Nat.ble_eq_true_of_le (Nat.le_refl (M + 1))
          have b2 : Nat.blt M M = false := by
            cases q : Nat.blt M M
            · rfl
            · exact absurd (Nat.le_of_ble_eq_true q) (Nat.lt_irrefl M)
          rw [b1, b2]; show w M = K.add K.zero (K.mul (w M) K.one); lib_ring
      cases e : m M
      · refine InSp.congr _ _ (hsub _ ih') (fun t _ => ?_)
        rw [step t]
        have hz : w M = K.zero := hw M (Nat.lt_of_succ_le hM) e
        rw [hz]; lib_ring
      · have hg : InSp K N (coordsM K m (M + 1)) (unitV K M) := by
          show InSp K N (cond (m M) (unitV K M :: coordsM K m M) (coordsM K m M)) (unitV K M)
          rw [e]; exact InSp.gen _ (List.Mem.head _)
        refine InSp.congr _ _ (InSp.add _ _ (hsub _ ih') (InSp.smul (w M) _ hg)) (fun t _ => ?_)
        exact (step t).symm
  refine InSp.congr _ _ (key N (Nat.le_refl N)) (fun t ht => ?_)
  show cond (Nat.blt t N) (w t) K.zero = w t
  have b : Nat.blt t N = true := Nat.ble_eq_true_of_le ht
  rw [b]; rfl

theorem suppL_le_cnt (dz : R → Bool) (W : List (Nat → R)) (m : Nat → Bool) :
    ∀ M, (∀ t, t < M → anyNZ dz W t = true → m t = true) → suppL dz W M ≤ cntM m M
  | 0, _ => Nat.le_refl 0
  | M + 1, h => by
    show suppL dz W M + cond (anyNZ dz W M) 1 0 ≤ cntM m M + cond (m M) 1 0
    have ih := suppL_le_cnt dz W m M (fun t ht hz => h t (Nat.lt_succ_of_lt ht) hz)
    cases e : anyNZ dz W M
    · exact Nat.le_trans ih (Nat.le_add_right _ _)
    · rw [h M (Nat.lt_succ_self M) e]; exact Nat.succ_le_succ ih

/-- The support mask of a vector. -/
def suppM (dz : R → Bool) (w : Nat → R) : Nat → Bool := fun t => !dz (w t)

theorem cnt_supp (dz : R → Bool) (w : Nat → R) : ∀ M, cntM (suppM dz w) M = scnt dz w M
  | 0 => rfl
  | M + 1 => by
    show cntM (suppM dz w) M + cond (!dz (w M)) 1 0 = scnt dz w M + cond (dz (w M)) 0 1
    rw [cnt_supp dz w M]; cases dz (w M) <;> rfl

theorem vanish_supp (F : Fld K) (w : Nat → R) : ∀ t, suppM F.dz w t = false → w t = K.zero := by
  intro t h
  apply F.hz
  cases e : F.dz (w t)
  · have h' : (!F.dz (w t)) = false := h
    rw [e] at h'; exact Bool.noConfusion h'
  · rfl

end LibAccMask

#print axioms LibAccMask.unitV
#print axioms LibAccMask.coordsM
#print axioms LibAccMask.cntM
#print axioms LibAccMask.setB
#print axioms LibAccMask.ext
#print axioms LibAccMask.masks
#print axioms LibAccMask.ext_mem
#print axioms LibAccMask.beq_false_of_lt
#print axioms LibAccMask.masks_full
#print axioms LibAccMask.anyNZ_coords
#print axioms LibAccMask.inSp_vanish
#print axioms LibAccMask.vanish_inSp
#print axioms LibAccMask.suppL_le_cnt
#print axioms LibAccMask.suppM
#print axioms LibAccMask.cnt_supp
#print axioms LibAccMask.vanish_supp
