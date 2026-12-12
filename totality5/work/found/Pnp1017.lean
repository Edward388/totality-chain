/-
  T330 piece 1017. found/Pnp1017 -- the comparison of Pnp1015 is computed (route (a)-3, toward V0c
  in P_RM: the loop state stL s q p = enc (tr s) (enc q (enc p [])) steps by gL, which reads the
  first bits of q and p, updates the three-valued state and drops one bit of each; after |q| steps
  the state is lexS 0 q p, so the test idxB q < idxB p for |q| = |p| is a computed one-bit test).

  stL, gL, fabT; gL_step: gL (stL s (a :: q) p) = stL (nxt s a (hdB p)) q (dp 1 p). iterL_lex: the
  states along the loop. cf_gL: gL is computed on triples. cf_lex: tr (lexS 0 (Q z) (P z)) is
  computed. bf_lt: [idxB (Q z) < idxB (P z)] is computed when |Q z| = |P z|.
    * stL, gL, fabT; fabT_val, nxt_sel, gL_step, isE3_stL, stL_len, iterL_lex, cf_gL, cf_lex, bf_lt.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1015
import found.Pnp995
import found.Pnp935

namespace Found.Pnp1017

open Found.Pnp3 (PE pe)
open Found.Pnp4 (enc)
open Found.Pnp23 (tr)
open Found.Owf37 (tk dp)
open Found.Owf215 (iterL)
open Found.Owf219 (CompF cf_comp cf_ext cf_mono IsE IsE2 fE sE cf_fst fE_enc sE_enc cf_pair)
open Found.Owf221 (IsE3 cf_third cf_snd)
open Found.Owf305 (bitv)
open Found.Pnp241 (selE sel_le sel_gt)
open Found.Pnp775 (idxB)
open Found.Pnp935 (hdB)
open Found.Pnp1010 (BF)
open Found.Pnp1015 (fab nxt lexS)

def stL (s : Nat) (q p : List Bool) : List Bool := enc (tr s) (enc q (enc p []))

def fabT (a b : Bool) : List Bool := tr (bitv (!a && b)) ++ tr (bitv (a && !b)) ++ tr (bitv (a && !b))

def gL (z : List Bool) : List Bool :=
  enc (selE (fabT (hdB (fE (sE z))) (hdB (fE (sE (sE z))))) (fE z) (fE z).length 0)
    (enc (dp 1 (fE (sE z))) (enc (dp 1 (fE (sE (sE z)))) []))

theorem fabT_val (a b : Bool) : fabT a b = tr (fab a b) := by
  unfold fabT fab
  rw [Found.Owf195.tr_app, Found.Owf195.tr_app]

theorem nxt_sel (s : Nat) (a b : Bool) : selE (fabT a b) (tr s) (tr s).length 0 = tr (nxt s a b) := by
  rw [Found.Owf147.tr_len]
  cases s with
  | zero => rw [sel_le _ _ 0 0 (Nat.le_refl 0), fabT_val]; rfl
  | succ k => rw [sel_gt _ _ (k + 1) 0 (Nat.succ_pos k)]; rfl

theorem gL_step (s : Nat) (a : Bool) (q p : List Bool) : gL (stL s (a :: q) p) = stL (nxt s a (hdB p)) q (dp 1 p) := by
  unfold gL stL
  rw [sE_enc, sE_enc, fE_enc, fE_enc, fE_enc]
  rw [Found.Pnp1015.dp1_cons]
  show enc (selE (fabT a (hdB p)) (tr s) (tr s).length 0) (enc q (enc (dp 1 p) [])) = _
  rw [nxt_sel]

theorem isE3_stL (s : Nat) (q p : List Bool) : IsE3 (stL s q p) := ⟨_, _, _, _, rfl⟩

theorem stL_len (s : Nat) (q p : List Bool) : (stL s q p).length = s + s + 2 + (q.length + q.length + 2 + (p.length + p.length + 2 + 0)) := by
  unfold stL
  rw [Found.Owf140.enc_len, Found.Owf140.enc_len, Found.Owf140.enc_len, Found.Owf147.tr_len]
  rfl

theorem iterL_lex (q0 p0 : List Bool) : forall i, i <= q0.length ->
    Exists fun s => Exists fun q => Exists fun p => iterL gL i (stL 0 q0 p0) = stL s q p /\
      lexS s q p = lexS 0 q0 p0 /\ q.length + i = q0.length /\ p.length <= p0.length /\ s <= 2
  | 0, _ => ⟨0, q0, p0, rfl, rfl, rfl, Nat.le_refl _, Nat.zero_le 2⟩
  | i + 1, hi => by
    obtain ⟨s, q, p, e, hv, hl, hp, hs⟩ := iterL_lex q0 p0 i (Nat.le_trans (Nat.le_succ i) hi)
    cases q with
    | nil =>
      have h0 : i = q0.length := by rw [← hl]; exact (Nat.zero_add i).symm
      rw [h0] at hi
      exact absurd hi (Nat.not_succ_le_self _)
    | cons a q' =>
      refine ⟨nxt s a (hdB p), q', dp 1 p, ?_, hv, ?_, Nat.le_trans (Found.Owf192.len_dp_le 1 p) hp,
        Found.Pnp1015.nxt_le s a _ hs⟩
      · rw [Found.Pnp995.iter_succ', e, gL_step]
      · rw [← hl]
        show q'.length + (i + 1) = q'.length + 1 + i
        rw [Nat.add_assoc, Nat.add_comm i 1]

theorem cf_gL : CompF IsE3 gL := by
  have cF : CompF IsE3 fE := cf_mono IsE IsE3 fE cf_fst (fun z h => by obtain ⟨a, b, c, r, e⟩ := h; exact ⟨a, _, e⟩)
  have cS : CompF IsE3 (fun z => fE (sE z)) := cf_mono IsE2 IsE3 _ cf_snd
    (fun z h => by obtain ⟨a, b, c, r, e⟩ := h; exact ⟨a, b, _, e⟩)
  have cT : CompF IsE3 (fun z => fE (sE (sE z))) := cf_third
  have hQ : BF IsE3 (fun z => hdB (fE (sE z))) :=
    cf_ext IsE3 _ _ (Found.Pnp935.cf_bitOf IsE3 _ cS) (fun z _ => (Found.Pnp935.bitOf_eq _).symm)
  have hP : BF IsE3 (fun z => hdB (fE (sE (sE z)))) :=
    cf_ext IsE3 _ _ (Found.Pnp935.cf_bitOf IsE3 _ cT) (fun z _ => (Found.Pnp935.bitOf_eq _).symm)
  have c1 : CompF IsE3 (fun z => tr (bitv (!hdB (fE (sE z)) && hdB (fE (sE (sE z)))))) :=
    Found.Pnp1010.cf_bit IsE3 _ (Found.Pnp1010.bf_and IsE3 _ _ (Found.Pnp1010.bf_not IsE3 _ hQ) hP)
  have c2 : CompF IsE3 (fun z => tr (bitv (hdB (fE (sE z)) && !hdB (fE (sE (sE z)))))) :=
    Found.Pnp1010.cf_bit IsE3 _ (Found.Pnp1010.bf_and IsE3 _ _ hQ (Found.Pnp1010.bf_not IsE3 _ hP))
  have cA : CompF IsE3 (fun z => fabT (hdB (fE (sE z))) (hdB (fE (sE (sE z))))) :=
    Found.Owf274.cf_app2 IsE3 _ _ (Found.Owf274.cf_app2 IsE3 _ _ c1 c2) c2
  have cLen : CompF IsE3 (fun z => tr (fE z).length) :=
    cf_comp IsE3 (fun _ => True) fE _ cF (Found.Owf222.cf_len _) (fun _ _ => True.intro)
  have cSel : CompF IsE3 (fun z => selE (fabT (hdB (fE (sE z))) (hdB (fE (sE (sE z))))) (fE z) (fE z).length 0) :=
    Found.Pnp1010.cf_sel IsE3 _ _ (fun z => (fE z).length) (fun _ => 0) cA cF cLen (Found.Owf222.cf_nil IsE3)
  have cD1 : CompF IsE3 (fun z => dp 1 (fE (sE z))) :=
    Found.Owf275.cf_dp2 IsE3 (fun _ => tr 1) _ (Found.Owf274.cf_one _) cS (fun _ => 1) (fun _ _ => rfl)
  have cD2 : CompF IsE3 (fun z => dp 1 (fE (sE (sE z)))) :=
    Found.Owf275.cf_dp2 IsE3 (fun _ => tr 1) _ (Found.Owf274.cf_one _) cT (fun _ => 1) (fun _ _ => rfl)
  exact Found.Owf274.cf_cons2 IsE3 _ _ cSel
    (Found.Owf274.cf_cons2 IsE3 _ _ cD1 (Found.Owf274.cf_cons2 IsE3 _ _ cD2 (Found.Owf222.cf_nil _)))

theorem e5 (a b : Nat) (ha : a <= 2) : a + a + 2 + (b + b + 2 + (b + b + 2 + 0)) <= 4 * b + 12 := by
  have h : a + a <= 4 := Nat.add_le_add ha ha
  refine Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right h 2) _) (Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_add_right _ 2))
  show 4 + 2 + (b + b + 2 + (b + b + 2 + 0)) = 4 * b + 10
  lib_nat

theorem cf_lex (R : List Bool -> Prop) (Q P : List Bool -> List Bool) (cQ : CompF R Q) (cP : CompF R P)
    (hl : forall z, R z -> (Q z).length = (P z).length) (B : PE)
    (hb : forall z, R z -> 4 * (Q z).length + 12 <= pe B z.length) :
    CompF R (fun z => tr (lexS 0 (Q z) (P z))) := by
  have c0 : CompF R (fun z => stL 0 (Q z) (P z)) :=
    Found.Owf274.cf_cons2 R _ _ (Found.Owf222.cf_nil R)
      (Found.Owf274.cf_cons2 R _ _ cQ (Found.Owf274.cf_cons2 R _ _ cP (Found.Owf222.cf_nil R)))
  have cJ : CompF R (fun z => tr (Q z).length) := cf_comp R (fun _ => True) Q _ cQ (Found.Owf222.cf_len _) (fun _ _ => True.intro)
  have cI := Found.Owf229.cf_iterG R IsE3 gL (fun z => stL 0 (Q z) (P z)) (fun z => tr (Q z).length) (fun z => (Q z).length)
    cf_gL c0 cJ (fun _ _ => rfl) B (fun z hz i hi => by
      obtain ⟨s, q, p, e, _, hq, hp, hs⟩ := iterL_lex (Q z) (P z) i (Nat.le_of_lt hi)
      rw [e]
      refine ⟨isE3_stL s q p, ?_⟩
      have hq' : q.length <= (Q z).length := by rw [← hq]; exact Nat.le_add_right _ _
      have hp' : p.length <= (Q z).length := by rw [hl z hz]; exact hp
      refine Nat.le_trans ?_ (hb z hz)
      rw [stL_len]
      refine Nat.le_trans ?_ (e5 s (Q z).length hs)
      exact Nat.add_le_add_left (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hq' hq') (Nat.le_refl 2))
        (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add hp' hp') 2) 0)) _)
  refine cf_ext R _ _ (cf_comp R IsE _ fE cI cf_fst (fun z _ => ?_)) (fun z _ => ?_)
  · obtain ⟨s, q, p, e, _, _, _, _⟩ := iterL_lex (Q z) (P z) (Q z).length (Nat.le_refl _)
    rw [e]
    exact ⟨_, _, rfl⟩
  · obtain ⟨s, q, p, e, hv, hq, _, _⟩ := iterL_lex (Q z) (P z) (Q z).length (Nat.le_refl _)
    show tr (lexS 0 (Q z) (P z)) = fE (iterL gL (Q z).length (stL 0 (Q z) (P z)))
    rw [e]
    cases q with
    | nil =>
      show tr (lexS 0 (Q z) (P z)) = fE (enc (tr s) (enc [] (enc p [])))
      rw [fE_enc, ← hv]
      rfl
    | cons b q' =>
      have h2 : 0 + (Q z).length < (q'.length + 1) + (Q z).length := Nat.add_lt_add_right (Nat.succ_pos q'.length) _
      rw [Nat.zero_add] at h2
      have h3 : (q'.length + 1) + (Q z).length = (Q z).length := hq
      rw [h3] at h2
      exact absurd h2 (Nat.lt_irrefl _)

theorem bf_lt (R : List Bool -> Prop) (Q P : List Bool -> List Bool) (cQ : CompF R Q) (cP : CompF R P)
    (hl : forall z, R z -> (Q z).length = (P z).length) (B : PE)
    (hb : forall z, R z -> 4 * (Q z).length + 12 <= pe B z.length) :
    BF R (fun z => Nat.blt (idxB (Q z)) (idxB (P z))) :=
  cf_ext R _ _ (Found.Pnp1010.bf_beq R (fun z => lexS 0 (Q z) (P z)) (fun _ => 1) (cf_lex R Q P cQ cP hl B hb)
      (Found.Owf274.cf_one R))
    (fun z hz => by
      show [Nat.blt (idxB (Q z)) (idxB (P z))] = [Nat.beq (lexS 0 (Q z) (P z)) 1]
      rw [Found.Pnp1015.lex_val (Q z) (P z) (hl z hz)])

end Found.Pnp1017

#print axioms Found.Pnp1017.fabT_val
#print axioms Found.Pnp1017.nxt_sel
#print axioms Found.Pnp1017.gL_step
#print axioms Found.Pnp1017.isE3_stL
#print axioms Found.Pnp1017.stL_len
#print axioms Found.Pnp1017.iterL_lex
#print axioms Found.Pnp1017.cf_gL
#print axioms Found.Pnp1017.e5
#print axioms Found.Pnp1017.cf_lex
#print axioms Found.Pnp1017.bf_lt
