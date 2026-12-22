/-
  T330 piece 2464. found/Pnp2464 -- parity projects to Sigma_3-SAT (cell 5', Sig3Lang lower bound, step 1).
  For a list x of m bits, pT m is a CNF template over plain variables (0, j): u = (0, 0) and v = (0, 1) are forced to
  true and false, z_0 = (0, 2) is forced to false, z_m = (0, m + 2) to true, and four 3-clauses per bit p force
  z_(p+1) = xor z_p x_p; the literal of x_p is the template literal (x_p, u) and its negation is (x_p, v), so every
  sign bit of the instance is a constant or an input bit (TLit). The filled CNF is satisfiable exactly when the parity
  of x is 1 (sem1, sem2, sat1, sat2), its shifted copy is a well-formed Sigma_3 instance once m + 4 <= 2^W (wf_pT), and
  so encSig3 W (shiftF (fC x (pT m))) is in Sig3Lang exactly when parN x 0 m = true (sig3_par). The encoding is the
  fixed template tS m W filled with the input bits (fill_tS), so substituting the template bits (constants or input
  variables, depth 1, size 1) into a formula g that decides Sig3Lang on inputs of length NS m W gives a formula for the
  parity of m bits (par_sig3), with depth at most dpA g + 1, size at most szA g + lvA g, and the same moduli and
  fan-in bounds (dp_par, sz_par, mod_par, modq_par, fan_par). NS m W = 9W + 18 + m(32 + 24W) (len_NS).
    * parL, parN, cT, chainT, pT, fC, xassoc, stepF, stepT, three, sem1, ps, alC, sem2, sat1, sat2, P0, mem1, mem3,
      bd_mono, chain_bd, pT_bd, wf_pT, sig3_par, fill_sh, tS, fill_tS, asg_fill, parN_shift, parN_asg, NS, sigS,
      par_sig3, dp_tbit, sz_tbit, mod_tbit, dp_par, sz_par, mod_par, ModQ, ModQL, modq_sub, modqL_sub, modq_par,
      fan_sub, fanL_sub, lenL_sub, fan_par, len_NS.
  CIC dependence: none.
-/
import lib.acc.AccSig3Bin
import lib.Semi
import lib.acc.AccCompose
import lib.acc.AccEwAF3
namespace Found.Pnp2464
set_option autoImplicit false
open Found.Pnp815 (AF AFL evA dpA dpL szA szL)
open LibAccCoEdCnf (Lit litT clT cnfT)
open LibAccBinCnf (TLit fillB fillLit fill)
open LibAccMcsp (Mem mapB)
open LibAccSig3Bin (Sig3Lang encSig3 shiftF WF)
open LibAccEwAF2 (asgB)
open LibAccCompose (substA substL)

/-- Parity of a list. -/
def parL : List Bool -> Bool
  | [] => false
  | b :: u => xor b (parL u)

/-- Parity of the k bits xs p, ..., xs (p + k - 1). -/
def parN (xs : Nat -> Bool) : Nat -> Nat -> Bool
  | _, 0 => false
  | p, k + 1 => xor (xs p) (parN xs (p + 1) k)

/-- The chain template from z_p: four 3-clauses per bit force z_(p+1) = xor z_p x_p; the last z is forced true. -/
def chainT : Nat -> Nat -> List (List TLit)
  | p, 0 => [[(Sum.inl true, (0, p + 2))]]
  | p, k + 1 =>
    [(Sum.inl true, (0, p + 2)), (Sum.inr p, (0, 0)), (Sum.inl false, (0, p + 1 + 2))] ::
    [(Sum.inl true, (0, p + 2)), (Sum.inr p, (0, 1)), (Sum.inl true, (0, p + 1 + 2))] ::
    [(Sum.inl false, (0, p + 2)), (Sum.inr p, (0, 0)), (Sum.inl true, (0, p + 1 + 2))] ::
    [(Sum.inl false, (0, p + 2)), (Sum.inr p, (0, 1)), (Sum.inl false, (0, p + 1 + 2))] :: chainT (p + 1) k

/-- The parity template: u true, v false, z_0 false, then the chain. -/
def pT (m : Nat) : List (List TLit) :=
  [(Sum.inl true, (0, 0))] :: [(Sum.inl false, (0, 1))] :: [(Sum.inl false, (0, 2))] :: chainT 0 m

/-- The template filled with the input bits. -/
def fC (xs : Nat -> Bool) (T : List (List TLit)) : List (List Lit) := mapB (mapB (fillLit xs)) T

theorem xassoc : forall a b c : Bool, xor (xor a b) c = xor a (xor b c)
  | false, false, false => rfl
  | false, false, true => rfl
  | false, true, false => rfl
  | false, true, true => rfl
  | true, false, false => rfl
  | true, false, true => rfl
  | true, true, false => rfl
  | true, true, true => rfl

/-- The four clauses of one bit hold exactly when z' = xor z b. -/
theorem stepF : forall z b z' r : Bool,
    ((z || (cond b true (!true) || (!z' || false))) && ((z || (cond b false (!false) || (z' || false))) &&
      ((!z || (cond b true (!true) || (z' || false))) && ((!z || (cond b false (!false) || (!z' || false))) && r)))) =
      true -> z' = xor z b /\ r = true
  | false, false, false, _, h => ⟨rfl, h⟩
  | false, false, true, _, h => nomatch h
  | false, true, false, _, h => nomatch h
  | false, true, true, _, h => ⟨rfl, h⟩
  | true, false, false, _, h => nomatch h
  | true, false, true, _, h => ⟨rfl, h⟩
  | true, true, false, _, h => ⟨rfl, h⟩
  | true, true, true, _, h => nomatch h

theorem stepT : forall z b r : Bool, r = true ->
    ((z || (cond b true (!true) || (!(xor z b) || false))) && ((z || (cond b false (!false) || (xor z b || false))) &&
      ((!z || (cond b true (!true) || (xor z b || false))) &&
        ((!z || (cond b false (!false) || (!(xor z b) || false))) && r)))) = true
  | false, false, _, h => h
  | false, true, _, h => h
  | true, false, _, h => h
  | true, true, _, h => h

theorem three : forall a b c r : Bool, ((a || false) && ((!b || false) && ((!c || false) && r))) = true ->
    a = true /\ b = false /\ c = false /\ r = true
  | true, false, false, _, h => ⟨rfl, rfl, rfl, h⟩
  | true, false, true, _, h => nomatch h
  | true, true, false, _, h => nomatch h
  | true, true, true, _, h => nomatch h
  | false, false, false, _, h => nomatch h
  | false, false, true, _, h => nomatch h
  | false, true, false, _, h => nomatch h
  | false, true, true, _, h => nomatch h

/-- **Soundness of the chain.** -/
theorem sem1 (xs : Nat -> Bool) (α : Prod Nat Nat -> Bool) (hu : α (0, 0) = true) (hv : α (0, 1) = false) :
    forall (k p : Nat), cnfT α (fC xs (chainT p k)) = true -> xor (α (0, p + 2)) (parN xs p k) = true
  | 0, p, h => by
    have h' : ((α (0, p + 2) || false) && true) = true := h
    cases e : α (0, p + 2) with
    | false => rw [e] at h'; exact nomatch h'
    | true => rfl
  | k + 1, p, h => by
    have h' : ((α (0, p + 2) || (cond (xs p) (α (0, 0)) (!α (0, 0)) || (!α (0, p + 1 + 2) || false))) &&
        ((α (0, p + 2) || (cond (xs p) (α (0, 1)) (!α (0, 1)) || (α (0, p + 1 + 2) || false))) &&
        ((!α (0, p + 2) || (cond (xs p) (α (0, 0)) (!α (0, 0)) || (α (0, p + 1 + 2) || false))) &&
        ((!α (0, p + 2) || (cond (xs p) (α (0, 1)) (!α (0, 1)) || (!α (0, p + 1 + 2) || false))) &&
          cnfT α (fC xs (chainT (p + 1) k)))))) = true := h
    rw [hu, hv] at h'
    have st := stepF (α (0, p + 2)) (xs p) (α (0, p + 1 + 2)) _ h'
    have ih := sem1 xs α hu hv k (p + 1) st.2
    rw [st.1, xassoc] at ih
    exact ih

/-- Prefix parities: z_j of the satisfying assignment. -/
def ps (xs : Nat -> Bool) : Nat -> Bool
  | 0 => false
  | j + 1 => xor (ps xs j) (xs j)

/-- The canonical assignment: u true, v false, z_j = ps xs j. -/
def alC (xs : Nat -> Bool) (v : Prod Nat Nat) : Bool :=
  match v.2 with
  | 0 => true
  | 1 => false
  | j + 2 => ps xs j

/-- **Completeness of the chain.** -/
theorem sem2 (xs : Nat -> Bool) :
    forall (k p : Nat), xor (ps xs p) (parN xs p k) = true -> cnfT (alC xs) (fC xs (chainT p k)) = true
  | 0, p, h => by
    show ((ps xs p || false) && true) = true
    have h' : xor (ps xs p) false = true := h
    cases e : ps xs p with
    | false => rw [e] at h'; exact nomatch h'
    | true => try rfl
  | k + 1, p, h => by
    have h2 : xor (ps xs p) (xor (xs p) (parN xs (p + 1) k)) = true := h
    rw [← xassoc] at h2
    show ((ps xs p || (cond (xs p) true (!true) || (!(xor (ps xs p) (xs p)) || false))) &&
        ((ps xs p || (cond (xs p) false (!false) || (xor (ps xs p) (xs p) || false))) &&
        ((!ps xs p || (cond (xs p) true (!true) || (xor (ps xs p) (xs p) || false))) &&
        ((!ps xs p || (cond (xs p) false (!false) || (!(xor (ps xs p) (xs p)) || false))) &&
          cnfT (alC xs) (fC xs (chainT (p + 1) k)))))) = true
    exact stepT (ps xs p) (xs p) _ (sem2 xs k (p + 1) h2)

theorem sat1 (xs : Nat -> Bool) (m : Nat) (α : Prod Nat Nat -> Bool) (h : cnfT α (fC xs (pT m)) = true) :
    parN xs 0 m = true := by
  have h' : ((α (0, 0) || false) && ((!α (0, 1) || false) && ((!α (0, 2) || false) &&
      cnfT α (fC xs (chainT 0 m))))) = true := h
  have t := three _ _ _ _ h'
  have s := sem1 xs α t.1 t.2.1 m 0 t.2.2.2
  have s' : xor (α (0, 2)) (parN xs 0 m) = true := s
  rw [t.2.2.1] at s'
  cases e : parN xs 0 m with
  | false => rw [e] at s'; exact nomatch s'
  | true => rfl

theorem sat2 (xs : Nat -> Bool) (m : Nat) (h : parN xs 0 m = true) : cnfT (alC xs) (fC xs (pT m)) = true := by
  have h' : xor (ps xs 0) (parN xs 0 m) = true := by
    show xor false (parN xs 0 m) = true
    rw [h]; try rfl
  show ((true || false) && ((!false || false) && ((!false || false) && cnfT (alC xs) (fC xs (chainT 0 m))))) = true
  exact sem2 xs m 0 h'

/-- Template literals with tag 0 and index at most B. -/
def P0 (B : Nat) (l : TLit) : Prop := l.2.1 = 0 /\ l.2.2 <= B

theorem mem1 (P : TLit -> Prop) (a l : TLit) (ha : P a) (h : Mem l [a]) : P l :=
  match h with
  | Or.inl e => by rw [e]; exact ha
  | Or.inr hh => nomatch hh

theorem mem3 (P : TLit -> Prop) (a b c l : TLit) (ha : P a) (hb : P b) (hc : P c) (h : Mem l [a, b, c]) : P l :=
  match h with
  | Or.inl e => by rw [e]; exact ha
  | Or.inr (Or.inl e) => by rw [e]; exact hb
  | Or.inr (Or.inr (Or.inl e)) => by rw [e]; exact hc
  | Or.inr (Or.inr (Or.inr hh)) => nomatch hh

theorem bd_mono (B B' : Nat) (h : B <= B') (l : TLit) (hl : P0 B l) : P0 B' l := ⟨hl.1, Nat.le_trans hl.2 h⟩

theorem le_a (p k : Nat) : p + 2 <= p + (k + 1) + 2 :=
  Nat.add_le_add_right (Nat.le_add_right p (k + 1)) 2

theorem le_b (p k : Nat) : p + 1 + 2 <= p + (k + 1) + 2 :=
  Nat.add_le_add_right (Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le k)) p) 2

theorem le_c (p k : Nat) : p + 1 + k + 2 <= p + (k + 1) + 2 := by
  have e : p + 1 + k + 2 = p + (k + 1) + 2 := by lib_nat
  rw [e]; exact Nat.le_refl _

theorem z0 (B : Nat) : P0 B (Sum.inr 0, (0, 0)) := ⟨rfl, Nat.zero_le B⟩

theorem chain_bd : forall (k p : Nat) (c : List TLit), Mem c (chainT p k) -> forall l : TLit, Mem l c -> P0 (p + k + 2) l
  | 0, p, c, hc, l, hl =>
    match hc with
    | Or.inl e => by
      rw [e] at hl
      exact mem1 (P0 (p + 0 + 2)) _ l ⟨rfl, Nat.le_refl _⟩ hl
    | Or.inr hh => nomatch hh
  | k + 1, p, c, hc, l, hl => by
    have A : P0 (p + (k + 1) + 2) (Sum.inl true, (0, p + 2)) := ⟨rfl, le_a p k⟩
    have A' : P0 (p + (k + 1) + 2) (Sum.inl false, (0, p + 2)) := ⟨rfl, le_a p k⟩
    have B : P0 (p + (k + 1) + 2) (Sum.inl true, (0, p + 1 + 2)) := ⟨rfl, le_b p k⟩
    have B' : P0 (p + (k + 1) + 2) (Sum.inl false, (0, p + 1 + 2)) := ⟨rfl, le_b p k⟩
    have U : P0 (p + (k + 1) + 2) (Sum.inr p, (0, 0)) := ⟨rfl, Nat.zero_le _⟩
    have V : P0 (p + (k + 1) + 2) (Sum.inr p, (0, 1)) := ⟨rfl, Nat.le_trans (Nat.le_add_left 1 1) (Nat.le_add_left 2 _)⟩
    match hc with
    | Or.inl e => rw [e] at hl; exact mem3 _ _ _ _ l A U B' hl
    | Or.inr (Or.inl e) => rw [e] at hl; exact mem3 _ _ _ _ l A V B hl
    | Or.inr (Or.inr (Or.inl e)) => rw [e] at hl; exact mem3 _ _ _ _ l A' U B hl
    | Or.inr (Or.inr (Or.inr (Or.inl e))) => rw [e] at hl; exact mem3 _ _ _ _ l A' V B' hl
    | Or.inr (Or.inr (Or.inr (Or.inr hh))) => exact bd_mono _ _ (le_c p k) l (chain_bd k (p + 1) c hh l hl)

theorem pT_bd (m : Nat) (c : List TLit) (hc : Mem c (pT m)) (l : TLit) (hl : Mem l c) : P0 (m + 2) l := by
  have h2 : 2 <= m + 2 := Nat.le_add_left 2 m
  match hc with
  | Or.inl e => rw [e] at hl; exact mem1 _ _ l ⟨rfl, Nat.zero_le _⟩ hl
  | Or.inr (Or.inl e) => rw [e] at hl; exact mem1 _ _ l ⟨rfl, Nat.le_trans (Nat.le_add_left 1 1) h2⟩ hl
  | Or.inr (Or.inr (Or.inl e)) => rw [e] at hl; exact mem1 _ _ l ⟨rfl, h2⟩ hl
  | Or.inr (Or.inr (Or.inr hh)) =>
    have e : 0 + m + 2 = m + 2 := by lib_nat
    have r := chain_bd m 0 c hh l hl
    rw [e] at r; exact r

/-- **Well-formed** once m + 4 <= 2^W. -/
theorem wf_pT (xs : Nat -> Bool) (m W : Nat) (hW : m + 4 <= 2 ^ W) : WF W (shiftF (fC xs (pT m))) := by
  intro c hc l hl
  match LibAccSig3Bin.mem_mapB_inv _ c _ hc with
  | ⟨c1, hc1, ec⟩ =>
    rw [ec] at hl
    match LibAccSig3Bin.mem_mapB_inv _ c1 _ hc1 with
    | ⟨c0, hc0, ec0⟩ =>
      match LibAccSig3Bin.mem_mapB_inv _ l _ hl with
      | ⟨l1, hl1, el⟩ =>
        rw [ec0] at hl1
        match LibAccSig3Bin.mem_mapB_inv _ l1 _ hl1 with
        | ⟨l0, hl0, el0⟩ =>
          have b := pT_bd m c0 hc0 l0 hl0
          rw [el, el0]
          have h1 : (LibAccSig3Bin.shiftL (fillLit xs l0)).2.1 = l0.2.1 + 2 := rfl
          have h2 : (LibAccSig3Bin.shiftL (fillLit xs l0)).2.2 = l0.2.2 := rfl
          rw [h1, h2, b.1]
          have h3 : m + 2 < 2 ^ W := Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self (m + 2))
            (Nat.le_succ (m + 3))) hW
          exact ⟨Nat.lt_of_le_of_lt (Nat.le_add_left (0 + 2) m) (by rw [Nat.zero_add]; exact h3),
            Nat.lt_of_le_of_lt b.2 h3⟩

/-- **The Sigma_3 instance of x is in Sig3Lang exactly when the parity of x is 1.** -/
theorem sig3_par (xs : Nat -> Bool) (m W : Nat) (hW : m + 4 <= 2 ^ W) :
    (Sig3Lang (encSig3 W (shiftF (fC xs (pT m)))) -> parN xs 0 m = true) /\
    (parN xs 0 m = true -> Sig3Lang (encSig3 W (shiftF (fC xs (pT m))))) :=
  ⟨fun ⟨W', f', hwf, he, ht⟩ => by
    have hi := LibAccSig3Bin.enc_inj W W' _ f' (wf_pT xs m W hW) hwf he
    rw [← hi.2] at ht
    match (LibAccSig3Bin.sat_sig3 _).1 ht with
    | ⟨α, hα⟩ => exact sat1 xs m α hα,
   fun h => ⟨W, _, wf_pT xs m W hW, rfl, (LibAccSig3Bin.sat_sig3 _).2 ⟨alC xs, sat2 xs m h⟩⟩⟩

theorem fill_sh (xs : Nat -> Bool) (T : List (List TLit)) :
    mapB (mapB (fillLit xs)) (mapB (mapB LibAccSig3Bin.shT) T) = shiftF (mapB (mapB (fillLit xs)) T) := by
  rw [shiftF, LibAccBinCnf.map_map, LibAccBinCnf.map_map]
  exact LibAccBinCnf.map_congr' _ _ (fun c => by
    rw [LibAccBinCnf.map_map, LibAccBinCnf.map_map]; exact LibAccBinCnf.map_congr' _ _ (fun l => rfl) c) _

/-- The template of the encoding: header constants, then the shifted CNF template. -/
def tS (m W : Nat) : List (Sum Bool Nat) :=
  LibAccBinCnf.cst (LibAccSig3Bin.hdr W) ++ LibAccBinCnf.tCnfB W (mapB (mapB LibAccSig3Bin.shT) (pT m))

theorem fill_tS (xs : Nat -> Bool) (m W : Nat) : fill xs (tS m W) = encSig3 W (shiftF (fC xs (pT m))) := by
  rw [tS, LibAccSig3Bin.fill_app, LibAccBinCnf.fill_cst, LibAccBinCnf.fill_cnf, fill_sh]; rfl

theorem asg_fill (x : Nat -> Bool) : forall (t : List (Sum Bool Nat)) (i : Nat),
    asgB (fill x t) i = evA x (LibAccSatLb.tbit (LibAccSatLb.getT t i))
  | [], i => by cases i <;> rfl
  | s :: _, 0 => by
    show fillB x s = _
    rw [LibAccSatLb.ev_tbit]; try rfl
  | _ :: t, i + 1 => asg_fill x t i

theorem parN_shift (b : Bool) (u : List Bool) : forall (k p : Nat), parN (asgB (b :: u)) (p + 1) k = parN (asgB u) p k
  | 0, _ => rfl
  | k + 1, p => by
    show xor (asgB u p) (parN (asgB (b :: u)) (p + 1 + 1) k) = xor (asgB u p) (parN (asgB u) (p + 1) k)
    rw [parN_shift b u k (p + 1)]

theorem parN_asg : forall x : List Bool, parN (asgB x) 0 x.length = parL x
  | [] => rfl
  | b :: u => by
    show xor b (parN (asgB (b :: u)) (0 + 1) u.length) = xor b (parL u)
    rw [parN_shift b u u.length 0, parN_asg u]

/-- The input length of the Sigma_3 instances for m bits. -/
def NS (m W : Nat) : Nat := (tS m W).length

/-- The projection: input bit i of the Sigma_3 formula becomes a constant or an input variable. -/
def sigS (m W : Nat) (i : Nat) : AF := LibAccSatLb.tbit (LibAccSatLb.getT (tS m W) i)

/-- **Parity from Sig3Lang**: a formula deciding Sig3Lang on inputs of length NS m W, with the template bits
  substituted, computes the parity of m bits. -/
theorem par_sig3 (L : List Bool -> Bool) (hL : forall y, (L y = true -> Sig3Lang y) /\ (Sig3Lang y -> L y = true))
    (m W : Nat) (hW : m + 4 <= 2 ^ W) (g : AF)
    (hg : forall y : List Bool, y.length = NS m W -> evA (asgB y) g = L y) (x : List Bool) (hx : x.length = m) :
    evA (asgB x) (substA (sigS m W) g) = parL x := by
  rw [LibAccCompose.ev_sub]
  have e1 : evA (fun i => evA (asgB x) (sigS m W i)) g = evA (asgB (fill (asgB x) (tS m W))) g :=
    LibAccCompose.ev_congr _ _ (fun i => (asg_fill (asgB x) (tS m W) i).symm) g
  rw [e1, hg (fill (asgB x) (tS m W)) (LibAccNechCount.len_map _ _), fill_tS]
  have hp : parN (asgB x) 0 m = parL x := by rw [← hx]; exact parN_asg x
  have sp := sig3_par (asgB x) m W hW
  cases e : parL x with
  | true =>
    rw [e] at hp
    exact (hL _).2 (sp.2 hp)
  | false =>
    cases hl : L (encSig3 W (shiftF (fC (asgB x) (pT m)))) with
    | false => rfl
    | true =>
      have q := sp.1 ((hL _).1 hl)
      rw [hp, e] at q
      exact nomatch q

theorem dp_tbit : forall s : Sum Bool Nat, dpA (LibAccSatLb.tbit s) <= 1
  | Sum.inl true => Nat.le_refl 1
  | Sum.inl false => Nat.le_refl 1
  | Sum.inr _ => Nat.zero_le 1

theorem sz_tbit : forall s : Sum Bool Nat, szA (LibAccSatLb.tbit s) <= 1
  | Sum.inl true => Nat.le_refl 1
  | Sum.inl false => Nat.le_refl 1
  | Sum.inr _ => Nat.zero_le 1

theorem mod_tbit (M : Nat) : forall s : Sum Bool Nat, LibAccModelTr.ModLe M (LibAccSatLb.tbit s)
  | Sum.inl true => True.intro
  | Sum.inl false => True.intro
  | Sum.inr _ => True.intro

/-- Depth grows by at most one. -/
theorem dp_par (m W : Nat) (g : AF) : dpA (substA (sigS m W) g) <= dpA g + 1 :=
  LibAccCompose.dp_sub _ 1 (fun _ => dp_tbit _) g

/-- Size grows by at most the number of leaves. -/
theorem sz_par (m W : Nat) (g : AF) : szA (substA (sigS m W) g) <= szA g + LibAccCompose.lvA g * 1 :=
  LibAccCompose.sz_sub _ 1 (fun _ => sz_tbit _) g

/-- The moduli bound is kept. -/
theorem mod_par (m W M : Nat) (g : AF) (h : LibAccModelTr.ModLe M g) : LibAccModelTr.ModLe M (substA (sigS m W) g) :=
  LibAccCompose.mod_sub _ M (fun _ => mod_tbit M _) g h

mutual
/-- Every MOD gate has modulus exactly P. -/
def ModQ (P : Nat) : AF -> Prop
  | .var _ => True
  | .neg f => ModQ P f
  | .andG l => ModQL P l
  | .orG l => ModQL P l
  | .modG m l => m = P /\ ModQL P l
def ModQL (P : Nat) : AFL -> Prop
  | .nil => True
  | .cons f l => ModQ P f /\ ModQL P l
end

mutual
theorem modq_sub (σ : Nat -> AF) (P : Nat) (hM : forall i, ModQ P (σ i)) : forall f : AF, ModQ P f -> ModQ P (substA σ f)
  | .var i, _ => hM i
  | .neg f, h => modq_sub σ P hM f h
  | .andG l, h => modqL_sub σ P hM l h
  | .orG l, h => modqL_sub σ P hM l h
  | .modG _ l, h => ⟨h.1, modqL_sub σ P hM l h.2⟩
theorem modqL_sub (σ : Nat -> AF) (P : Nat) (hM : forall i, ModQ P (σ i)) :
    forall l : AFL, ModQL P l -> ModQL P (substL σ l)
  | .nil, _ => True.intro
  | .cons f l, h => ⟨modq_sub σ P hM f h.1, modqL_sub σ P hM l h.2⟩
end

theorem modq_tbit (P : Nat) : forall s : Sum Bool Nat, ModQ P (LibAccSatLb.tbit s)
  | Sum.inl true => True.intro
  | Sum.inl false => True.intro
  | Sum.inr _ => True.intro

/-- Every MOD gate keeps modulus P. -/
theorem modq_par (m W P : Nat) (g : AF) (h : ModQ P g) : ModQ P (substA (sigS m W) g) :=
  modq_sub _ P (fun _ => modq_tbit P _) g h

theorem lenL_sub (σ : Nat -> AF) : forall l : AFL, LibAccEwAF3.lenL (substL σ l) = LibAccEwAF3.lenL l
  | .nil => rfl
  | .cons _ l => congrArg Nat.succ (lenL_sub σ l)

mutual
theorem fan_sub (σ : Nat -> AF) (K : Nat) (hK : forall i, LibAccEwAF3.FanK K (σ i)) :
    forall f : AF, LibAccEwAF3.FanK K f -> LibAccEwAF3.FanK K (substA σ f)
  | .var i, _ => hK i
  | .neg f, h => fan_sub σ K hK f h
  | .andG l, h => ⟨by rw [lenL_sub]; exact h.1, fanL_sub σ K hK l h.2⟩
  | .orG l, h => ⟨by rw [lenL_sub]; exact h.1, fanL_sub σ K hK l h.2⟩
  | .modG _ l, h => fanL_sub σ K hK l h
theorem fanL_sub (σ : Nat -> AF) (K : Nat) (hK : forall i, LibAccEwAF3.FanK K (σ i)) :
    forall l : AFL, LibAccEwAF3.FanKL K l -> LibAccEwAF3.FanKL K (substL σ l)
  | .nil, _ => True.intro
  | .cons f l, h => ⟨fan_sub σ K hK f h.1, fanL_sub σ K hK l h.2⟩
end

theorem fan_tbit (K : Nat) : forall s : Sum Bool Nat, LibAccEwAF3.FanK K (LibAccSatLb.tbit s)
  | Sum.inl true => ⟨Nat.zero_le K, True.intro⟩
  | Sum.inl false => ⟨Nat.zero_le K, True.intro⟩
  | Sum.inr _ => True.intro

/-- The fan-in bound is kept. -/
theorem fan_par (m W K : Nat) (g : AF) (h : LibAccEwAF3.FanK K g) : LibAccEwAF3.FanK K (substA (sigS m W) g) :=
  fan_sub _ K (fun _ => fan_tbit K _) g h

theorem sum_sh (W : Nat) : forall T : List (List TLit),
    LibAccBinCnf.sumL (LibAccBinCnf.lenCl W) (mapB (mapB LibAccSig3Bin.shT) T) =
      LibAccBinCnf.sumL (LibAccBinCnf.lenCl W) T
  | [] => rfl
  | c :: T => by
    show 2 + (mapB LibAccSig3Bin.shT c).length * (2 + 2 * W) +
        LibAccBinCnf.sumL (LibAccBinCnf.lenCl W) (mapB (mapB LibAccSig3Bin.shT) T) =
      2 + c.length * (2 + 2 * W) + LibAccBinCnf.sumL (LibAccBinCnf.lenCl W) T
    rw [sum_sh W T, LibAccNechCount.len_map]

theorem chain_len (W : Nat) : forall k p : Nat,
    LibAccBinCnf.sumL (LibAccBinCnf.lenCl W) (chainT p k) = 4 + 2 * W + k * (32 + 24 * W)
  | 0, _ => by
    show 2 + 1 * (2 + 2 * W) + 0 = 4 + 2 * W + 0 * (32 + 24 * W)
    generalize W = a; lib_nat
  | k + 1, p => by
    show 2 + 3 * (2 + 2 * W) + (2 + 3 * (2 + 2 * W) + (2 + 3 * (2 + 2 * W) + (2 + 3 * (2 + 2 * W) +
      LibAccBinCnf.sumL (LibAccBinCnf.lenCl W) (chainT (p + 1) k)))) = 4 + 2 * W + (k + 1) * (32 + 24 * W)
    rw [chain_len W k (p + 1)]
    generalize W = a; generalize k = b; lib_nat

/-- **Input length**: NS m W = 9W + 18 + m(32 + 24W). -/
theorem len_NS (m W : Nat) : NS m W = 9 * W + 18 + m * (32 + 24 * W) := by
  show (LibAccBinCnf.cst (LibAccSig3Bin.hdr W) ++ LibAccBinCnf.tCnfB W (mapB (mapB LibAccSig3Bin.shT) (pT m))).length = _
  rw [LibAccNechED.lenApp, LibAccBinCnf.len_cst, LibAccSig3Bin.len_hdr, LibAccBinCnf.len_tmpl, sum_sh]
  show W + 1 + (1 + (2 + 1 * (2 + 2 * W) + (2 + 1 * (2 + 2 * W) + (2 + 1 * (2 + 2 * W) +
    LibAccBinCnf.sumL (LibAccBinCnf.lenCl W) (chainT 0 m))))) = _
  rw [chain_len]
  generalize W = a; generalize m = b; lib_nat

end Found.Pnp2464

#print axioms Found.Pnp2464.xassoc
#print axioms Found.Pnp2464.stepF
#print axioms Found.Pnp2464.stepT
#print axioms Found.Pnp2464.three
#print axioms Found.Pnp2464.sem1
#print axioms Found.Pnp2464.sem2
#print axioms Found.Pnp2464.sat1
#print axioms Found.Pnp2464.sat2
#print axioms Found.Pnp2464.mem1
#print axioms Found.Pnp2464.mem3
#print axioms Found.Pnp2464.bd_mono
#print axioms Found.Pnp2464.le_a
#print axioms Found.Pnp2464.le_b
#print axioms Found.Pnp2464.le_c
#print axioms Found.Pnp2464.z0
#print axioms Found.Pnp2464.chain_bd
#print axioms Found.Pnp2464.pT_bd
#print axioms Found.Pnp2464.wf_pT
#print axioms Found.Pnp2464.sig3_par
#print axioms Found.Pnp2464.fill_sh
#print axioms Found.Pnp2464.fill_tS
#print axioms Found.Pnp2464.asg_fill
#print axioms Found.Pnp2464.parN_shift
#print axioms Found.Pnp2464.parN_asg
#print axioms Found.Pnp2464.par_sig3
#print axioms Found.Pnp2464.dp_tbit
#print axioms Found.Pnp2464.sz_tbit
#print axioms Found.Pnp2464.mod_tbit
#print axioms Found.Pnp2464.dp_par
#print axioms Found.Pnp2464.sz_par
#print axioms Found.Pnp2464.mod_par
#print axioms Found.Pnp2464.modq_sub
#print axioms Found.Pnp2464.modqL_sub
#print axioms Found.Pnp2464.modq_tbit
#print axioms Found.Pnp2464.modq_par
#print axioms Found.Pnp2464.lenL_sub
#print axioms Found.Pnp2464.fan_sub
#print axioms Found.Pnp2464.fanL_sub
#print axioms Found.Pnp2464.fan_tbit
#print axioms Found.Pnp2464.fan_par
#print axioms Found.Pnp2464.sum_sh
#print axioms Found.Pnp2464.chain_len
#print axioms Found.Pnp2464.len_NS
