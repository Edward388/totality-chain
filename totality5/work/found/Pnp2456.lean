/-
  T330 piece 2456. found/Pnp2456 -- Sig3Lang is a sig3 language (M8, Sig3Lang bridge step 3).

  phi0 reads z = enc y (enc A (enc B C)), parses y (Pnp2453.prs) into a CNF f and accepts when the occurrence vector A
  is consistent on the tag-0 variables and either B is inconsistent on the tag-1 variables or C is consistent on the
  tag >= 2 variables and the CNF holds under the occurrence values (PhiF). Then sig3 phi0 y = true exactly when y is in
  Sig3Lang (bridge). The forward way writes the assignments at every occurrence (mapV); the backward way reads a
  function back from the first occurrence of each variable (fst), so no choice is used. With phi0 computed in
  polynomial time (BF, the next pieces), a language deciding Sig3Lang outside InAccD gives S5 (s5_of_lang).
    * zeros, len_zeros, PhiF, Phi, phi0, phi0_enc, aOf, bOf, cOf, agree_fwd, agree_bwd, truth_iff, fa2_iff, sig3_iff,
      occ_le, bridge, acc_ext, s5_of_lang.
  CIC dependence: none.
-/
import found.Pnp2455
import found.Pnp2453

namespace Found.Pnp2456

set_option autoImplicit false

open LibAccCoEdCnf (Lit cnfT joinL)
open LibAccSig3Bin (Sig3Lang Sig3True comb encSig3 WF hdr)
open LibAccBinCnf (encCnfB encClB)
open Found.Pnp191 (asg)
open Found.Pnp4 (enc)
open Found.Pnp261 (fET fET_enc)
open Found.Pnp266 (wR wR_enc)
open Found.Pnp2329 (InAccD)
open Found.Pnp267 (T)
open Found.Pnp1010 (BF)
open Found.Pnp2453 (prs prs_enc prs_sound)
open Found.Pnp2455 (qv qv_refl band_true OccG occ_intro occ_at pv3 cnfO cnfO_eq consK consL_true fst fst_val mapV
  len_mapV asg_mapV cons_mapV)
open LibAccRestrict (anyB allBits anyB_all)

def zeros (n : Nat) : List Bool := Found.Pnp2454.gen n (fun _ => false)

theorem len_zeros (n : Nat) : (zeros n).length = n := Found.Pnp2454.len_gen n _

def PhiF (f : List (List Lit)) (A B C : List Bool) : Bool :=
  consK 0 A (joinL f) && (!consK 1 B (joinL f) || (consK 2 C (joinL f) && cnfO A B C f 0))

def Phi (y A B C : List Bool) : Bool :=
  match prs y with
  | none => false
  | some (_, f) => PhiF f A B C

def phi0 (z : List Bool) : Bool := Phi (fET z) (fET (wR z)) (fET (wR (wR z))) (wR (wR (wR z)))

theorem phi0_enc (y A B C : List Bool) : phi0 (enc y (enc A (enc B C))) = Phi y A B C := by
  unfold phi0
  rw [fET_enc, wR_enc, fET_enc, wR_enc, fET_enc, wR_enc]

def aOf (A : List Bool) (O : List Lit) (i : Nat) : Bool := fst 0 A (0, i) O 0
def bOf (B : List Bool) (O : List Lit) (i : Nat) : Bool := fst 1 B (1, i) O 0
def cOf (C : List Bool) (O : List Lit) (v : Prod Nat Nat) : Bool := fst 2 C (v.1 + 2, v.2) O 0

theorem agree_fwd (O : List Lit) (a : Nat -> Bool) (B : List Bool) (c : Prod Nat Nat -> Bool) (r1 r2 : List Bool)
    (hB : consK 1 B O = true) :
    OccG (fun j l => pv3 (mapV (fun v => a v.2) O ++ r1) B (mapV (comb a (bOf B O) c) O ++ r2) j l =
      comb a (bOf B O) c l.2) O 0 := by
  refine occ_intro _ O 0 (fun j l ha => ?_)
  cases l with
  | mk s v =>
    cases v with
    | mk t i =>
      cases t with
      | zero => exact asg_mapV (fun v => a v.2) r1 O 0 j (s, (0, i)) [] rfl ha
      | succ t =>
        cases t with
        | zero =>
          have hc := occ_at _ O 0 j (s, (1, i)) (consL_true 1 B O O 0 hB) ha
          exact (fst_val 1 B (1, i) (asg B j) O 0 j (s, (1, i)) hc ha (qv_refl (1, i))).symm
        | succ t => exact asg_mapV (comb a (bOf B O) c) r2 O 0 j (s, (t + 2, i)) [] rfl ha

theorem agree_bwd (O : List Lit) (A : List Bool) (b : Nat -> Bool) (C : List Bool) (r : List Bool)
    (hA : consK 0 A O = true) (hC : consK 2 C O = true) :
    OccG (fun j l => pv3 A (mapV (fun v => b v.2) O ++ r) C j l = comb (aOf A O) b (cOf C O) l.2) O 0 := by
  refine occ_intro _ O 0 (fun j l ha => ?_)
  cases l with
  | mk s v =>
    cases v with
    | mk t i =>
      cases t with
      | zero =>
        have hc := occ_at _ O 0 j (s, (0, i)) (consL_true 0 A O O 0 hA) ha
        exact (fst_val 0 A (0, i) (asg A j) O 0 j (s, (0, i)) hc ha (qv_refl (0, i))).symm
      | succ t =>
        cases t with
        | zero => exact asg_mapV (fun v => b v.2) r O 0 j (s, (1, i)) [] rfl ha
        | succ t =>
          have hc := occ_at _ O 0 j (s, (t + 2, i)) (consL_true 2 C O O 0 hC) ha
          exact (fst_val 2 C (t + 2, i) (asg C j) O 0 j (s, (t + 2, i)) hc ha (qv_refl (t + 2, i))).symm

theorem truth_iff (f : List (List Lit)) (n : Nat) (hn : (joinL f).length <= n) :
    Sig3True f <-> Exists fun A : List Bool => A.length = n /\ forall B : List Bool, B.length = n ->
      Exists fun C : List Bool => C.length = n /\ PhiF f A B C = true := by
  have ⟨d, hd⟩ := Nat.le.dest hn
  have hlen : forall g : Prod Nat Nat -> Bool, (mapV g (joinL f) ++ zeros d).length = n := fun g => by
    rw [Found.Pnp2398.len_appG, len_mapV, len_zeros, hd]
  constructor
  · intro ⟨a, H⟩
    refine ⟨mapV (fun v => a v.2) (joinL f) ++ zeros d, hlen _, fun B _ => ?_⟩
    cases hb : consK 1 B (joinL f) with
    | false =>
      refine ⟨zeros n, len_zeros n, ?_⟩
      show (consK 0 (mapV (fun v => a v.2) (joinL f) ++ zeros d) (joinL f) &&
        (!consK 1 B (joinL f) || (consK 2 (zeros n) (joinL f) && cnfO _ B (zeros n) f 0))) = true
      rw [cons_mapV 0 _ _ (joinL f), hb]
      try rfl
    | true =>
      have ⟨c, hc⟩ := H (bOf B (joinL f))
      refine ⟨mapV (comb a (bOf B (joinL f)) c) (joinL f) ++ zeros d, hlen _, ?_⟩
      have hev := cnfO_eq _ _ _ (comb a (bOf B (joinL f)) c) f 0
        (agree_fwd (joinL f) a B c (zeros d) (zeros d) hb)
      show (consK 0 (mapV (fun v => a v.2) (joinL f) ++ zeros d) (joinL f) &&
        (!consK 1 B (joinL f) || (consK 2 (mapV (comb a (bOf B (joinL f)) c) (joinL f) ++ zeros d) (joinL f) &&
          cnfO _ B _ f 0))) = true
      rw [cons_mapV 0 _ _ (joinL f), hb, cons_mapV 2 _ _ (joinL f), hev, hc]
      try rfl
  · intro ⟨A, _, H⟩
    have ⟨C0, _, h0⟩ := H (zeros n) (len_zeros n)
    have hA : consK 0 A (joinL f) = true := (band_true _ _ h0).1
    refine ⟨aOf A (joinL f), fun b => ?_⟩
    have ⟨C, _, hC⟩ := H (mapV (fun v => b v.2) (joinL f) ++ zeros d) (hlen _)
    have h2 := (band_true _ _ hC).2
    rw [cons_mapV 1 _ _ (joinL f)] at h2
    have h3 : (consK 2 C (joinL f) && cnfO A (mapV (fun v => b v.2) (joinL f) ++ zeros d) C f 0) = true := h2
    have ⟨hc2, hev⟩ := band_true _ _ h3
    refine ⟨cOf C (joinL f), ?_⟩
    rw [<- cnfO_eq _ _ _ _ f 0 (agree_bwd (joinL f) A b C (zeros d) hA hc2)]
    exact hev

theorem fa2_iff (phi : List Bool -> Bool) (y A : List Bool) : Found.Pnp2452.fa2 phi y A = true <->
    forall B : List Bool, B.length = y.length -> Found.Pnp2452.ex1 phi y A B = true := by
  constructor
  · intro h B hB
    cases he : Found.Pnp2452.ex1 phi y A B with
    | true => rfl
    | false =>
      have h1 : anyB (fun b => !Found.Pnp2452.ex1 phi y A b) (allBits y.length) = true :=
        (anyB_all _ _).2 ⟨B, hB, by rw [he]; try rfl⟩
      have h2 : Found.Pnp2452.fa2 phi y A = false := by
        show (!anyB (fun b => !Found.Pnp2452.ex1 phi y A b) (allBits y.length)) = false
        rw [h1]
        try rfl
      rw [h2] at h
      exact Bool.noConfusion h
  · intro h
    cases hx : anyB (fun b => !Found.Pnp2452.ex1 phi y A b) (allBits y.length) with
    | false =>
      show (!anyB (fun b => !Found.Pnp2452.ex1 phi y A b) (allBits y.length)) = true
      rw [hx]
      try rfl
    | true =>
      have ⟨B, hB, hb⟩ := (anyB_all _ _).1 hx
      rw [h B hB] at hb
      exact Bool.noConfusion hb

theorem sig3_iff (phi : List Bool -> Bool) (y : List Bool) : Found.Pnp2452.sig3 phi y = true <->
    Exists fun A : List Bool => A.length = y.length /\ forall B : List Bool, B.length = y.length ->
      Exists fun C : List Bool => C.length = y.length /\ phi (enc y (enc A (enc B C))) = true := by
  constructor
  · intro h
    have ⟨A, hA, ha⟩ := (anyB_all _ _).1 h
    exact ⟨A, hA, fun B hB => (anyB_all _ _).1 ((fa2_iff phi y A).1 ha B hB)⟩
  · intro ⟨A, hA, H⟩
    exact (anyB_all _ _).2 ⟨A, hA, (fa2_iff phi y A).2 (fun B hB => (anyB_all _ _).2 (H B hB))⟩

theorem occ_le (W : Nat) : forall f : List (List Lit), (joinL f).length <= (encCnfB W f).length
  | [] => Nat.zero_le _
  | c :: f => by
    show (c ++ joinL f).length <= (encClB W c ++ encCnfB W f).length + 1
    rw [Found.Pnp2398.len_appG, Found.Pnp2398.len_appG]
    exact Nat.le_trans (Nat.add_le_add (Nat.le_of_lt (Found.Pnp2453.len_cl W c)) (occ_le W f)) (Nat.le_succ _)

/-- **sig3 phi0 is Sig3Lang.** -/
theorem bridge (y : List Bool) : Found.Pnp2452.sig3 phi0 y = true <-> Sig3Lang y := by
  refine (sig3_iff phi0 y).trans ?_
  cases hp : prs y with
  | none =>
    constructor
    · intro ⟨A, _, H⟩
      have ⟨C, _, hc⟩ := H (zeros y.length) (len_zeros _)
      rw [phi0_enc] at hc
      unfold Phi at hc
      rw [hp] at hc
      exact Bool.noConfusion hc
    · intro ⟨W, f, hw, hy, _⟩
      rw [hy, prs_enc W f hw] at hp
      cases hp
  | some p =>
    cases p with
    | mk W f =>
      have ⟨hy, hw⟩ := prs_sound y W f hp
      have hn : (joinL f).length <= y.length := by
        rw [hy]
        show (joinL f).length <= (hdr W ++ encCnfB W f).length
        rw [Found.Pnp2398.len_appG]
        exact Nat.le_trans (occ_le W f) (Nat.le_add_left _ _)
      have key := truth_iff f y.length hn
      constructor
      · intro ⟨A, hA, H⟩
        refine ⟨W, f, hw, hy, key.2 ⟨A, hA, fun B hB => ?_⟩⟩
        have ⟨C, hC, hc⟩ := H B hB
        refine ⟨C, hC, ?_⟩
        rw [phi0_enc] at hc
        unfold Phi at hc
        rw [hp] at hc
        exact hc
      · intro ⟨W', f', hw', hy', ht⟩
        have e : some (W', f') = some (W, f) := by
          rw [<- prs_enc W' f' hw', <- hy', hp]
        have ef := (Prod.mk.inj (Option.some.inj e)).2
        rw [ef] at ht
        have ⟨A, hA, H⟩ := key.1 ht
        refine ⟨A, hA, fun B hB => ?_⟩
        have ⟨C, hC, hc⟩ := H B hB
        refine ⟨C, hC, ?_⟩
        rw [phi0_enc]
        unfold Phi
        rw [hp]
        exact hc

theorem acc_ext (L L' : List Bool -> Bool) (h : forall x, L x = L' x) (hL : InAccD L) : InAccD L' := by
  have ⟨e, d, M, hf⟩ := hL
  refine ⟨e, d, M, fun n => ?_⟩
  have ⟨f, h1, h2, h3, hv⟩ := hf n
  exact ⟨f, h1, h2, h3, fun x hx => (hv x hx).trans (h x)⟩

/-- A Boolean language deciding Sig3Lang outside InAccD gives S5, once phi0 is computed (BF). -/
theorem s5_of_lang (hphi0 : BF T phi0) (L : List Bool -> Bool) (hL : forall y, L y = true <-> Sig3Lang y)
    (hn : Not (InAccD L)) : Found.Pnp2329.S5 :=
  Found.Pnp2452.s5_of_sig3 phi0 hphi0
    (fun h => hn (acc_ext _ _ (fun y => Found.Pnp2452.bool_eq _ _ ((bridge y).trans (hL y).symm)) h))

end Found.Pnp2456

#print axioms Found.Pnp2456.len_zeros
#print axioms Found.Pnp2456.phi0_enc
#print axioms Found.Pnp2456.agree_fwd
#print axioms Found.Pnp2456.agree_bwd
#print axioms Found.Pnp2456.truth_iff
#print axioms Found.Pnp2456.fa2_iff
#print axioms Found.Pnp2456.sig3_iff
#print axioms Found.Pnp2456.occ_le
#print axioms Found.Pnp2456.bridge
#print axioms Found.Pnp2456.acc_ext
#print axioms Found.Pnp2456.s5_of_lang
