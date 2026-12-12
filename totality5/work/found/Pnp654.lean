/-
  T330 piece 654. found/Pnp654 -- the tree loop runs on the register machine (route W,
  algorithmic side: Pnp632 for any tree whose node operations are computed on codes).

  Under SB every stack entry has fuel at most M (sb_fuel). Along the binary loop from [(m, x)],
  with at most Kc children per node, node codes of length at most Lc and tree value at most 2^E,
  every state code has length at most NB E m Kc Lc (stB_len): the accumulator has no high zeros
  and value at most the tree value (Pnp651), the stack at most (m + 1) Kc entries of fuel at most m.
  From the computed flagged step (Pnp653.cf_gK) take its stage list and polynomial, the block I and
  its clock Q; the rounds of the while stage follow the flagged loop (hK_eq), the flags are 1 before
  the first empty stack and 0 there (flagsB), and with Pnp613.it_resW:

    the program IterW Q I, on enc (1^N) (enc [] (code of [(m, x)] with flag 1)), N = NB E m Kc Lc,
    returns the code of a state whose accumulator is the tree value in binary, within
    itTW N K |z0| W (ecost Q N) (itB N (pe Q N) W (maxR I + 17)) steps, K <= nd m x (tree_rm).

    * NB, z0T;
    * sb_fuel, dom0, stB_len, dl_trajB, flagsB, hK_eq, tree_rm.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp653
import found.Owf216

namespace Found.Pnp654

open Found.Pnp3 (PE pe)
open Found.Pnp4 (enc)
open Found.Pnp23 (tr)
open Found.Owf4 (resRM)
open Found.Owf127 (maxR)
open Found.Owf140 (enc_len)
open Found.Owf215 (iterL stepI)
open Found.Owf132 (CompN)
open Found.Owf188 (QOf)
open Found.Owf216 (step_eq)
open Found.Owf219 (CompF)
open Found.Owf305 (bitv)
open Found.Pnp611 (val)
open Found.Pnp613 (IterW hF dl lb dl_snoc lb_snoc it_resW itTW)
open Found.Pnp614 (cList)
open Found.Pnp629 (flg)
open Found.Pnp631 (NZ)
open Found.Pnp635 (mapF stepG iterG tv nd run_tree)
open Found.Pnp648 (cS stG stepK SG PC PK)
open Found.Pnp650 (SB sb_iter sb_len sb_one)
open Found.Pnp651 (acc_le_tv nz_bits cList_len stG_len)
open Found.Pnp652 (stepB iterB iterB_rel)
open Found.Pnp653 (gK hK cf_gK iterW_valB stop_runB NEB flg_nilK flg_consK flg_oneK)

/-- Under SB every entry has fuel at most M. -/
theorem sb_fuel {α : Type} (M K : Nat) (hK : 1 <= K) :
    forall S : List (Nat × α), SB M K S -> forall p, p ∈ S -> p.1 <= M
  | [], _, _, hp => by cases hp
  | q :: T, h, p, hp => by
    cases hp with
    | head =>
      cases Nat.lt_or_ge M q.1 with
      | inr r => exact r
      | inl r =>
        have h1 : (M + 1) * K <= q.1 * K := Nat.mul_le_mul_right K r
        have h2 : q.1 * K < T.length + 1 + q.1 * K :=
          Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_of_eq (Nat.add_comm _ 1)))
            (Nat.add_le_add_right (Nat.le_add_left 1 T.length) _)
        exact absurd (Nat.le_trans h.1 h1) (Nat.not_le_of_gt h2)
    | tail _ hp' => exact sb_fuel M K hK T h.2 p hp'

/-- The state bound. -/
def NB (E m Kc Lc : Nat) : Nat :=
  (E + 1) + (E + 1) + 2 + ((m + 1) * Kc * (2 * (m + m + 2 + Lc) + 2) + (m + 1) * Kc * (2 * (m + m + 2 + Lc) + 2) + 2 + 0)

section
variable {α : Type} (lf : α -> Bool) (v : α -> Nat) (kids : α -> List α) (cd : α -> List Bool)
  (lfB vB kB : List Bool -> List Bool) (d0 : List Bool) (Dom : α -> Prop)
  (hl : forall x, Dom x -> lfB (cd x) = tr (bitv (lf x)))
  (hv : forall x, Dom x -> val (vB (cd x)) = v x)
  (hk : forall m x, Dom x -> kB (enc (tr m) (cd x)) = cList (cS cd) (mapF m (kids x)))
  (hD : forall x, Dom x -> lf x = false -> forall y, y ∈ kids x -> Dom y)
  (hne : forall x, lf x = false -> Exists fun y => Exists fun ys => kids x = y :: ys)
include hl hv hk hD hne

omit hl hv hk hD hne in
theorem dom0 (m : Nat) (x : α) (hx : Dom x) : forall p, p ∈ [(m, x)] -> Dom p.2 := fun p hp => by
  cases hp with
  | head => exact hx
  | tail _ h => cases h

omit hl hk in
/-- Every state code along the binary loop is within the bound. -/
theorem stB_len (E Kc Lc m : Nat) (x : α) (hx : Dom x) (hKc : 1 <= Kc) (hkc : forall y, (kids y).length <= Kc)
    (hLc : forall y, Dom y -> (cd y).length <= Lc) (hE : tv lf v kids m x <= 2 ^ E) (i : Nat) :
    (stG cd (iterB lf kids cd vB i ([], [(m, x)])).1 (iterB lf kids cd vB i ([], [(m, x)])).2).length <= NB E m Kc Lc := by
  have rel := iterB_rel lf v kids cd vB Dom hv hD [] [(m, x)] (dom0 Dom m x hx) True.intro i
  have ⟨r1, r2, r3, r4⟩ := rel
  have hSB : SB m Kc (iterB lf kids cd vB i ([], [(m, x)])).2 := by
    rw [r1]
    exact sb_iter lf v kids m Kc hkc i (val [], [(m, x)]) (sb_one m Kc hKc x)
  have hA : (iterB lf kids cd vB i ([], [(m, x)])).1.length <= E + 1 := by
    refine nz_bits E _ r3 ?_
    rw [r2]
    exact Nat.le_trans (acc_le_tv lf v kids hne m x i) hE
  have hC : (cList (cS cd) (iterB lf kids cd vB i ([], [(m, x)])).2).length <= (m + 1) * Kc * (2 * (m + m + 2 + Lc) + 2) :=
    Nat.le_trans (cList_len cd m Lc _ (fun p hp => ⟨sb_fuel m Kc hKc _ hSB p hp, hLc p.2 (r4 p hp)⟩))
      (Nat.mul_le_mul_right _ (sb_len m Kc _ hSB))
  rw [stG_len]
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add hA hA) 2)
    (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add hC hC) 2) 0)

/-- The start state with flag 1. -/
def z0T (m : Nat) (x : α) : List Bool := stG cd [] [(m, x)] ++ [true]

omit hne in
theorem dl_trajB (m : Nat) (x : α) (hx : Dom x) : forall i : Nat,
    dl (iterL (hK lfB vB kB d0) i (z0T cd m x)) =
      stG cd (iterB lf kids cd vB i ([], [(m, x)])).1 (iterB lf kids cd vB i ([], [(m, x)])).2
  | 0 => dl_snoc true _
  | i + 1 => by
    show dl (iterL (hK lfB vB kB d0) (i + 1) (stG cd [] [(m, x)] ++ [true])) = _
    rw [iterW_valB lf v kids cd lfB vB kB d0 Dom hl hv hk hD i [] [(m, x)] true
      (dom0 Dom m x hx)]
    have ⟨b, hb⟩ := flg_oneK cd (iterB lf kids cd vB (i + 1) ([], [(m, x)])).2
    rw [hb]
    exact dl_snoc b _

omit hne in
theorem flagsB (m : Nat) (x : α) (hx : Dom x) (K : Nat)
    (hE : (iterB lf kids cd vB K ([], [(m, x)])).2 = []) (hN : forall i, i < K -> NEB (iterB lf kids cd vB i ([], [(m, x)])).2) :
    (forall j, j < K -> lb (iterL (hK lfB vB kB d0) j (z0T cd m x)) = true) /\ lb (iterL (hK lfB vB kB d0) K (z0T cd m x)) = false := by
  have h0 := dom0 Dom m x hx
  cases K with
  | zero =>
    have h' : [(m, x)] = ([] : List (Nat × α)) := hE
    cases h'
  | succ k =>
    refine ⟨fun j hj => ?_, ?_⟩
    · cases j with
      | zero => exact lb_snoc true _
      | succ i =>
        show lb (iterL (hK lfB vB kB d0) (i + 1) (stG cd [] [(m, x)] ++ [true])) = true
        rw [iterW_valB lf v kids cd lfB vB kB d0 Dom hl hv hk hD i [] [(m, x)] true h0]
        have ⟨p, S', e⟩ := hN (i + 1) hj
        rw [e, flg_consK]
        exact lb_snoc true _
    · show lb (iterL (hK lfB vB kB d0) (k + 1) (stG cd [] [(m, x)] ++ [true])) = false
      rw [iterW_valB lf v kids cd lfB vB kB d0 Dom hl hv hk hD k [] [(m, x)] true h0, hE, flg_nilK]
      exact lb_snoc false _
end

theorem hK_eq (g : List Bool -> List Bool) (P : List Bool -> Prop) (Fs : List (List Found.Pnp20.Ins)) (cf : PE)
    (hc : forall z y, (P z /\ y = g z) -> Found.Owf125.frun Fs (pe cf z.length) z = some y) (N : Nat) :
    forall (j : Nat) (x : List Bool), (forall i, i < j -> P (dl (iterL (fun w => g (dl w)) i x)) /\
        (dl (iterL (fun w => g (dl w)) i x)).length <= N) ->
      iterL (hF (QOf Fs cf) (CompN Fs cf) N) j x = iterL (fun w => g (dl w)) j x
  | 0, _, _ => rfl
  | j + 1, x, H => by
    show iterL _ j (stepI (QOf Fs cf) (CompN Fs cf) N (dl x)) = iterL (fun w => g (dl w)) j (g (dl x))
    rw [step_eq g P Fs cf hc N (dl x) (H 0 (Nat.zero_lt_succ j)).1 (H 0 (Nat.zero_lt_succ j)).2]
    exact hK_eq g P Fs cf hc N j (g (dl x)) (fun i hi => H (i + 1) (Nat.succ_lt_succ hi))

/-- The tree loop on the register machine: one program for all start nodes, the tree value in binary,
  time K <= nd m x rounds of a polynomial in the state bound. -/
theorem tree_rm {α : Type} (lf : α -> Bool) (v : α -> Nat) (kids : α -> List α) (cd : α -> List Bool)
    (lfB vB kB : List Bool -> List Bool) (d0 : List Bool) (Dom : α -> Prop)
    (hl : forall x, Dom x -> lfB (cd x) = tr (bitv (lf x)))
    (hv : forall x, Dom x -> val (vB (cd x)) = v x)
    (hk : forall m x, Dom x -> kB (enc (tr m) (cd x)) = cList (cS cd) (mapF m (kids x)))
    (hD : forall x, Dom x -> lf x = false -> forall y, y ∈ kids x -> Dom y)
    (hne : forall x, lf x = false -> Exists fun y => Exists fun ys => kids x = y :: ys)
    (clf : CompF (PC cd Dom) lfB) (cvB : CompF (PC cd Dom) vB) (ckB : CompF (PK cd Dom) kB)
    (cd0 : CompF (fun _ => True) (fun _ => d0)) (hd0 : PC cd Dom d0) :
    Exists fun Q : PE => Exists fun I : List Found.Pnp20.Ins =>
      forall (E Kc Lc m : Nat) (x : α), Dom x -> 1 <= Kc -> (forall y, (kids y).length <= Kc) ->
        (forall y, Dom y -> (cd y).length <= Lc) -> tv lf v kids m x <= 2 ^ E ->
        Exists fun K => Exists fun a => K <= nd lf kids m x /\ val a = tv lf v kids m x /\
          forall T, itTW (NB E m Kc Lc) K (z0T cd m x).length (NB E m Kc Lc + pe Q (NB E m Kc Lc))
              (Found.Pnp36.ecost Q (NB E m Kc Lc))
              (Found.Owf215.itB (NB E m Kc Lc) (pe Q (NB E m Kc Lc)) (NB E m Kc Lc + pe Q (NB E m Kc Lc)) (maxR I + 17)) <= T ->
            resRM (IterW Q I) T (enc (tr (NB E m Kc Lc)) (enc (tr 0) (z0T cd m x))) = some (stG cd a []) := by
  have ⟨Fs, cf, hc⟩ := cf_gK lf kids cd lfB vB kB d0 Dom hl hk clf cvB ckB cd0 hd0
  refine ⟨QOf Fs cf, CompN Fs cf, ?_⟩
  intro E Kc Lc m x hx hKc hkc hLc hE
  have ⟨K, hKn, hEm, hV, _, hN⟩ := stop_runB lf v kids cd vB Dom hv hD hne m x hx
  refine ⟨K, (iterB lf kids cd vB K ([], [(m, x)])).1, hKn, hV, ?_⟩
  intro T hT
  have h0 := dom0 Dom m x hx
  have traj : forall i, SG cd Dom (dl (iterL (fun w => gK lfB vB kB d0 (dl w)) i (z0T cd m x))) /\
      (dl (iterL (fun w => gK lfB vB kB d0 (dl w)) i (z0T cd m x))).length <= NB E m Kc Lc := fun i => by
    have e : dl (iterL (fun w => gK lfB vB kB d0 (dl w)) i (z0T cd m x)) =
        stG cd (iterB lf kids cd vB i ([], [(m, x)])).1 (iterB lf kids cd vB i ([], [(m, x)])).2 :=
      dl_trajB lf v kids cd lfB vB kB d0 Dom hl hv hk hD m x hx i
    rw [e]
    exact ⟨⟨_, _, rfl, (iterB_rel lf v kids cd vB Dom hv hD [] [(m, x)] h0 True.intro i).2.2.2⟩,
      stB_len lf v kids cd vB Dom hv hD hne E Kc Lc m x hx hKc hkc hLc hE i⟩
  have eqK := hK_eq (gK lfB vB kB d0) (SG cd Dom) Fs cf hc (NB E m Kc Lc) K (z0T cd m x) (fun i _ => traj i)
  have eqj : forall j, j < K -> iterL (hF (QOf Fs cf) (CompN Fs cf) (NB E m Kc Lc)) j (z0T cd m x) =
      iterL (fun w => gK lfB vB kB d0 (dl w)) j (z0T cd m x) :=
    fun j _ => hK_eq (gK lfB vB kB d0) (SG cd Dom) Fs cf hc (NB E m Kc Lc) j (z0T cd m x) (fun i _ => traj i)
  have ⟨f1, f2⟩ := flagsB lf v kids cd lfB vB kB d0 Dom hl hv hk hD m x hx K hEm hN
  have hz : (z0T cd m x).length <= NB E m Kc Lc + pe (QOf Fs cf) (NB E m Kc Lc) + 1 := by
    have e : (z0T cd m x).length = (stG cd [] [(m, x)]).length + 1 := Found.Owf140.lenB_app _ [true]
    rw [e]
    exact Nat.succ_le_succ (Nat.le_trans (stB_len lf v kids cd vB Dom hv hD hne E Kc Lc m x hx hKc hkc hLc hE 0)
      (Nat.le_add_right _ _))
  have r := it_resW (QOf Fs cf) (CompN Fs cf) (NB E m Kc Lc) K (NB E m Kc Lc + pe (QOf Fs cf) (NB E m Kc Lc)) (z0T cd m x) hz
    (Nat.le_add_left _ _) (fun j hj => by rw [eqj j hj]; exact f1 j hj) (by rw [eqK]; exact f2) T hT
  have dK : dl (iterL (fun w => gK lfB vB kB d0 (dl w)) K (z0T cd m x)) =
      stG cd (iterB lf kids cd vB K ([], [(m, x)])).1 (iterB lf kids cd vB K ([], [(m, x)])).2 :=
    dl_trajB lf v kids cd lfB vB kB d0 Dom hl hv hk hD m x hx K
  rw [r, eqK, dK, hEm]

end Found.Pnp654

#print axioms Found.Pnp654.sb_fuel
#print axioms Found.Pnp654.dom0
#print axioms Found.Pnp654.stB_len
#print axioms Found.Pnp654.dl_trajB
#print axioms Found.Pnp654.flagsB
#print axioms Found.Pnp654.hK_eq
#print axioms Found.Pnp654.tree_rm
