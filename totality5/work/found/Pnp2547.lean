/-
  T330 piece 2547. found/Pnp2547 -- chain 6-7, RedPP step 5g: the OR gadget as a template, and its width.
  The OR gadget orF of Pnp2541 is rebuilt on template literals (orT: selector and guard literals have fixed polarity,
  the blocks are templates shifted by renFT). Filling commutes with every step (fill_guard, fill_gl, fill_sel,
  fill_orT), so the Sigma_3 encoding of the shifted OR of the filled blocks is one fixed template filled with x
  (encOr_fill). If every block has tags below 4 and indices below M (as Pnp2545.wl_bd gives), then the OR has tags
  at most t and indices below M when 4 |Fs| <= t and |Fs| <= M (or_bd), and the shifted OR is well formed at any
  width W with t + 3 <= 2^W and M <= 2^W (wf_or).
    * BT, cl_ren, cnf_ren, cnf_guard_bd, a6, a7, a8, gl_bd, sel_bd, or_bd, cl_shift, cnf_shift, cl_mem, wf_of, wf_or,
      renT, renCm, renF_map, guardT, glT, selT, orT, FL, fill_guard, fill_renT, fill_gl, fill_sel, len_mapB, fill_orT,
      fill_shift, encOr_fill.
  CIC dependence: none.
-/
import found.Pnp2545
import found.Pnp2541
import lib.Semi
namespace Found.Pnp2547
set_option autoImplicit false
open LibAccCoEdCnf (Lit)
open LibAccMcsp (mapB Mem)
open LibAccBinCnf (TLit fillB fillLit fill cst tCnfB map_map map_congr' fill_cnf fill_cst)
open LibAccSig3Bin (shiftF shiftL encSig3 hdr WF fill_app shT)
open Found.Pnp2529 (ClP CnfP cnfP_app cnfP_mono)
open Found.Pnp2531 (ren renC renF)
open Found.Pnp2541 (guard gl sel orF nthF)
open Found.Pnp2545 (BdV)
open Found.Pnp2533 (map_app')

/-- Tag below T, index below M. -/
def BT (T M : Nat) (v : Prod Nat Nat) : Prop := v.1 < T /\ v.2 < M

theorem cl_ren (M s : Nat) : forall c : List Lit, ClP (BdV M) c -> ClP (BT (4 + s) M) (renC s c)
  | [], _ => trivial
  | _ :: c, h => ⟨⟨Nat.add_lt_add_right h.1.1 s, h.1.2⟩, cl_ren M s c h.2⟩

theorem cnf_ren (M s : Nat) : forall f : List (List Lit), CnfP (BdV M) f -> CnfP (BT (4 + s) M) (renF s f)
  | [], _ => trivial
  | c :: f, h => ⟨cl_ren M s c h.1, cnf_ren M s f h.2⟩

theorem cnf_guard_bd (T M t j : Nat) (ht : t < T) (hj : j < M) :
    forall f : List (List Lit), CnfP (BT T M) f -> CnfP (BT T M) (guard t j f)
  | [], _ => trivial
  | _ :: f, h => ⟨⟨⟨ht, hj⟩, h.1⟩, cnf_guard_bd T M t j ht hj f h.2⟩

theorem a6 (j L : Nat) : 4 + 4 * j <= 4 * (j + (L + 1)) := by
  rw [show 4 * (j + (L + 1)) = (4 + 4 * j) + 4 * L by lib_nat]; exact Nat.le_add_right _ _

theorem a7 (j L : Nat) : 4 * (j + (L + 1)) = 4 * (j + 1 + L) := by lib_nat

theorem a8 (j L : Nat) : j + (L + 1) = j + 1 + L := by lib_nat

theorem gl_bd (t M : Nat) : forall (Fs : List (List (List Lit))) (j : Nat),
    (forall p, p < Fs.length -> CnfP (BdV M) (nthF Fs p)) -> 4 * (j + Fs.length) <= t -> j + Fs.length <= M ->
    CnfP (BT (t + 1) M) (gl t j Fs)
  | [], _, _, _, _ => trivial
  | f :: Fs, j, hb, ht, hm => by
    show CnfP (BT (t + 1) M) (guard t j (renF (4 * j) f) ++ gl t (j + 1) Fs)
    have hjM : j < M := Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self j)
      (Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le Fs.length)) j)) hm
    refine cnfP_app _ _ _ (cnf_guard_bd _ M t j (Nat.lt_succ_self t) hjM _ ?_) ?_
    · exact cnfP_mono (fun v (hv : BT (4 + 4 * j) M v) =>
        (⟨Nat.lt_of_lt_of_le hv.1 (Nat.le_trans (a6 j Fs.length) (Nat.le_trans ht (Nat.le_succ t))), hv.2⟩ :
          BT (t + 1) M v)) _ (cnf_ren M (4 * j) f (hb 0 (Nat.zero_lt_succ _)))
    · exact gl_bd t M Fs (j + 1) (fun p hp => hb (p + 1) (Nat.succ_lt_succ hp))
        (by rw [← a7]; exact ht) (by rw [← a8]; exact hm)

theorem sel_bd (t M : Nat) : forall (m j : Nat), j + m <= M -> ClP (BT (t + 1) M) (sel t j m)
  | 0, _, _ => trivial
  | m + 1, j, h => ⟨⟨Nat.lt_succ_self t, Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self j)
      (Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le m)) j)) h⟩,
      sel_bd t M m (j + 1) (by rw [← a8]; exact h)⟩

/-- **Bounds of the OR of bounded blocks.** -/
theorem or_bd (t M : Nat) (Fs : List (List (List Lit)))
    (hb : forall p, p < Fs.length -> CnfP (BdV M) (nthF Fs p)) (ht : 4 * Fs.length <= t) (hm : Fs.length <= M) :
    CnfP (BT (t + 1) M) (orF t Fs) :=
  ⟨sel_bd t M Fs.length 0 (by rw [Nat.zero_add]; exact hm),
    gl_bd t M Fs 0 hb (by rw [Nat.zero_add]; exact ht) (by rw [Nat.zero_add]; exact hm)⟩

theorem cl_shift (T M : Nat) : forall c : List Lit, ClP (BT T M) c -> ClP (BT (T + 2) M) (mapB shiftL c)
  | [], _ => trivial
  | _ :: c, h => ⟨⟨Nat.add_lt_add_right h.1.1 2, h.1.2⟩, cl_shift T M c h.2⟩

theorem cnf_shift (T M : Nat) : forall f : List (List Lit), CnfP (BT T M) f -> CnfP (BT (T + 2) M) (shiftF f)
  | [], _ => trivial
  | c :: f, h => ⟨cl_shift T M c h.1, cnf_shift T M f h.2⟩

theorem cl_mem (P : Prod Nat Nat -> Prop) : forall c : List Lit, ClP P c -> forall l, Mem l c -> P l.2
  | [], _, _, hm => nomatch hm
  | l' :: c, h, l, hm => by
    cases hm with
    | inl e => rw [e]; exact h.1
    | inr hm' => exact cl_mem P c h.2 l hm'

theorem wf_of (T M W : Nat) (hT : T <= 2 ^ W) (hM : M <= 2 ^ W) :
    forall f : List (List Lit), CnfP (BT T M) f -> WF W f
  | [], _, _, hc, _, _ => nomatch hc
  | c' :: f, h, c, hc, l, hl => by
    cases hc with
    | inl e =>
      rw [e] at hl
      have q := cl_mem (BT T M) c' h.1 l hl
      exact ⟨Nat.lt_of_lt_of_le q.1 hT, Nat.lt_of_lt_of_le q.2 hM⟩
    | inr hc' => exact wf_of T M W hT hM f h.2 c hc' l hl

/-- **The shifted OR of bounded blocks is well formed at width W.** -/
theorem wf_or (t M W : Nat) (Fs : List (List (List Lit)))
    (hb : forall p, p < Fs.length -> CnfP (BdV M) (nthF Fs p)) (ht : 4 * Fs.length <= t) (hm : Fs.length <= M)
    (hW : t + 3 <= 2 ^ W) (hMW : M <= 2 ^ W) : WF W (shiftF (orF t Fs)) :=
  wf_of (t + 1 + 2) M W hW hMW _ (cnf_shift _ M _ (or_bd t M Fs hb ht hm))

def renT (s : Nat) (l : TLit) : TLit := (l.1, (l.2.1 + s, l.2.2))

theorem renCm (s : Nat) : forall c : List Lit, renC s c = mapB (ren s) c
  | [] => rfl
  | l :: c => congrArg (List.cons (ren s l)) (renCm s c)

theorem renF_map (s : Nat) : forall f : List (List Lit), renF s f = mapB (mapB (ren s)) f
  | [] => rfl
  | c :: f => by
    show renC s c :: renF s f = mapB (ren s) c :: mapB (mapB (ren s)) f
    rw [renCm, renF_map s f]

def guardT (t j : Nat) : List (List TLit) -> List (List TLit)
  | [] => []
  | c :: f => ((Sum.inl false, (t, j)) :: c) :: guardT t j f

def glT (t : Nat) : Nat -> List (List (List TLit)) -> List (List TLit)
  | _, [] => []
  | j, T :: Ts => guardT t j (mapB (mapB (renT (4 * j))) T) ++ glT t (j + 1) Ts

def selT (t : Nat) : Nat -> Nat -> List TLit
  | _, 0 => []
  | j, m + 1 => (Sum.inl true, (t, j)) :: selT t (j + 1) m

/-- The OR gadget on templates. -/
def orT (t : Nat) (Ts : List (List (List TLit))) : List (List TLit) := selT t 0 Ts.length :: glT t 0 Ts

/-- Fill a template CNF. -/
def FL (x : Nat -> Bool) (T : List (List TLit)) : List (List Lit) := mapB (mapB (fillLit x)) T

theorem fill_guard (x : Nat -> Bool) (t j : Nat) : forall T : List (List TLit), FL x (guardT t j T) = guard t j (FL x T)
  | [] => rfl
  | c :: T => by
    show ((false, (t, j)) :: mapB (fillLit x) c) :: FL x (guardT t j T) = ((false, (t, j)) :: mapB (fillLit x) c) :: guard t j (FL x T)
    rw [fill_guard x t j T]

theorem fill_renT (x : Nat -> Bool) (s : Nat) (T : List (List TLit)) :
    FL x (mapB (mapB (renT s)) T) = renF s (FL x T) := by
  rw [renF_map, FL, FL, map_map, map_map]
  exact map_congr' _ _ (fun c => by rw [map_map, map_map]; exact map_congr' _ _ (fun _ => rfl) c) _

theorem fill_gl (x : Nat -> Bool) (t : Nat) : forall (Ts : List (List (List TLit))) (j : Nat),
    FL x (glT t j Ts) = gl t j (mapB (FL x) Ts)
  | [], _ => rfl
  | T :: Ts, j => by
    show FL x (guardT t j (mapB (mapB (renT (4 * j))) T) ++ glT t (j + 1) Ts) =
      guard t j (renF (4 * j) (FL x T)) ++ gl t (j + 1) (mapB (FL x) Ts)
    rw [FL, map_app', ← FL, ← FL, fill_guard, fill_renT, fill_gl x t Ts (j + 1)]

theorem fill_sel (x : Nat -> Bool) (t : Nat) : forall (m j : Nat), mapB (fillLit x) (selT t j m) = sel t j m
  | 0, _ => rfl
  | m + 1, j => congrArg (List.cons (true, (t, j))) (fill_sel x t m (j + 1))

theorem len_mapB {A B : Type} (f : A -> B) : forall l : List A, (mapB f l).length = l.length
  | [] => rfl
  | _ :: l => congrArg Nat.succ (len_mapB f l)

/-- **Filling commutes with the OR gadget.** -/
theorem fill_orT (x : Nat -> Bool) (t : Nat) (Ts : List (List (List TLit))) :
    FL x (orT t Ts) = orF t (mapB (FL x) Ts) := by
  show mapB (fillLit x) (selT t 0 Ts.length) :: FL x (glT t 0 Ts) = sel t 0 (mapB (FL x) Ts).length :: gl t 0 (mapB (FL x) Ts)
  rw [fill_sel, fill_gl, len_mapB]

theorem fill_shift (x : Nat -> Bool) (T : List (List TLit)) : FL x (mapB (mapB shT) T) = shiftF (FL x T) := by
  rw [shiftF, FL, FL, map_map, map_map]
  exact map_congr' _ _ (fun c => by rw [map_map, map_map]; exact map_congr' _ _ (fun _ => rfl) c) _

/-- **Projection**: the Sigma_3 encoding of the shifted OR of the filled blocks is one template filled with x. -/
theorem encOr_fill (x : Nat -> Bool) (t W : Nat) (Ts : List (List (List TLit))) :
    encSig3 W (shiftF (orF t (mapB (FL x) Ts))) = fill x (cst (hdr W) ++ tCnfB W (mapB (mapB shT) (orT t Ts))) := by
  rw [fill_app, fill_cst, fill_cnf, ← FL, fill_shift, fill_orT]; rfl

end Found.Pnp2547

#print axioms Found.Pnp2547.cl_ren
#print axioms Found.Pnp2547.cnf_ren
#print axioms Found.Pnp2547.cnf_guard_bd
#print axioms Found.Pnp2547.a6
#print axioms Found.Pnp2547.a7
#print axioms Found.Pnp2547.a8
#print axioms Found.Pnp2547.gl_bd
#print axioms Found.Pnp2547.sel_bd
#print axioms Found.Pnp2547.or_bd
#print axioms Found.Pnp2547.cl_shift
#print axioms Found.Pnp2547.cnf_shift
#print axioms Found.Pnp2547.cl_mem
#print axioms Found.Pnp2547.wf_of
#print axioms Found.Pnp2547.wf_or
#print axioms Found.Pnp2547.renCm
#print axioms Found.Pnp2547.renF_map
#print axioms Found.Pnp2547.fill_guard
#print axioms Found.Pnp2547.fill_renT
#print axioms Found.Pnp2547.fill_gl
#print axioms Found.Pnp2547.fill_sel
#print axioms Found.Pnp2547.len_mapB
#print axioms Found.Pnp2547.fill_orT
#print axioms Found.Pnp2547.fill_shift
#print axioms Found.Pnp2547.encOr_fill
