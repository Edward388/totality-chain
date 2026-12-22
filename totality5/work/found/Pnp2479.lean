/-
  T330 piece 2479. found/Pnp2479 -- W37 tool (b'), step 2: inner product projects to Sigma_3-SAT.
  Walls avoided: W44 (the target is moved, exactly, from IP to Sig3Lang; no approximation), W41, W8. Unlike parity
  (Pnp2464), IP is outside the exact class of Pnp2466-2477 (Pnp2475.ip_bound), so this projection is what carries the
  exact lower bounds to Sig3Lang itself.
  For bits x_0 .. x_(2m-1), iT m is a CNF template over plain variables: u = (0,0) true, v = (0,1) false, z_0 = (0,2)
  false, and for pair p (bits r = 2p, r + 1) with z = (0,q), y = (0,q+1), z' = (0,q+2): three clauses force
  y = x_r and x_(r+1) (input bits only as signs of literals on u and v) and four 3-clauses force z' = z xor y; the last
  z is forced true. The filled CNF is satisfiable exactly when IP of x is 1 (sem1, sem2, sat1, sat2), it is a
  well-formed Sigma_3 instance once 2m + 4 <= 2^W (wf_iT), so encSig3 W (shiftF (fC x (iT m))) is in Sig3Lang exactly
  when ipN x 0 m = true (sig3_ip).
    * ipN, chainI, iT, stepI, stepIT, sem1, valA, valA_congr, sem2, alI, sat1, sat2, le_q, le_r, mem2, chainI_bd, iT_bd, wf_iT,
      sig3_ip, tI, fill_tI.
  CIC dependence: none.
-/
import found.Pnp2464
import lib.Semi
namespace Found.Pnp2479
set_option autoImplicit false
open LibAccCoEdCnf (Lit litT clT cnfT)
open LibAccBinCnf (TLit fillB fillLit fill)
open LibAccMcsp (Mem mapB)
open LibAccSig3Bin (Sig3Lang encSig3 shiftF WF)
open Found.Pnp2464 (fC xassoc three mem1 mem3 bd_mono P0)

/-- Inner product of the k pairs (xs r, xs (r+1)), (xs (r+2), xs (r+3)), ... -/
def ipN (xs : Nat -> Bool) : Nat -> Nat -> Bool
  | _, 0 => false
  | r, k + 1 => xor (xs r && xs (r + 1)) (ipN xs (r + 2) k)

/-- The IP chain template from z = (0, q), pair bits r, r + 1. -/
def chainI : Nat -> Nat -> Nat -> List (List TLit)
  | _, q, 0 => [[(Sum.inl true, (0, q))]]
  | r, q, k + 1 =>
    [(Sum.inl false, (0, q + 1)), (Sum.inr r, (0, 0))] ::
    [(Sum.inl false, (0, q + 1)), (Sum.inr (r + 1), (0, 0))] ::
    [(Sum.inl true, (0, q + 1)), (Sum.inr r, (0, 1)), (Sum.inr (r + 1), (0, 1))] ::
    [(Sum.inl true, (0, q)), (Sum.inl true, (0, q + 1)), (Sum.inl false, (0, q + 2))] ::
    [(Sum.inl true, (0, q)), (Sum.inl false, (0, q + 1)), (Sum.inl true, (0, q + 2))] ::
    [(Sum.inl false, (0, q)), (Sum.inl true, (0, q + 1)), (Sum.inl true, (0, q + 2))] ::
    [(Sum.inl false, (0, q)), (Sum.inl false, (0, q + 1)), (Sum.inl false, (0, q + 2))] :: chainI (r + 2) (q + 2) k

/-- The IP template: u true, v false, z_0 false, then the chain. -/
def iT (m : Nat) : List (List TLit) :=
  [(Sum.inl true, (0, 0))] :: [(Sum.inl false, (0, 1))] :: [(Sum.inl false, (0, 2))] :: chainI 0 2 m

/-- The seven clauses of one pair force y = a and b, z' = z xor y. -/
theorem stepI : forall z a b y z' r : Bool,
    ((!y || (cond a true (!true) || false)) && ((!y || (cond b true (!true) || false)) &&
      ((y || (cond a false (!false) || (cond b false (!false) || false))) &&
      ((z || (y || (!z' || false))) && ((z || (!y || (z' || false))) &&
      ((!z || (y || (z' || false))) && ((!z || (!y || (!z' || false))) && r))))))) = true ->
    y = (a && b) /\ z' = xor z y /\ r = true := by
  intro z a b y z' r h
  cases z <;> cases a <;> cases b <;> cases y <;> cases z' <;> first | exact ⟨rfl, rfl, h⟩ | exact Bool.noConfusion h

theorem stepIT : forall z a b r : Bool, r = true ->
    ((!(a && b) || (cond a true (!true) || false)) && ((!(a && b) || (cond b true (!true) || false)) &&
      (((a && b) || (cond a false (!false) || (cond b false (!false) || false))) &&
      ((z || ((a && b) || (!(xor z (a && b)) || false))) && ((z || (!(a && b) || (xor z (a && b) || false))) &&
      ((!z || ((a && b) || (xor z (a && b) || false))) && ((!z || (!(a && b) || (!(xor z (a && b)) || false))) &&
        r))))))) = true := by
  intro z a b r h
  cases z <;> cases a <;> cases b <;> exact h

/-- **Soundness of the chain.** -/
theorem sem1 (xs : Nat -> Bool) (α : Prod Nat Nat -> Bool) (hu : α (0, 0) = true) (hv : α (0, 1) = false) :
    forall (k r q : Nat), cnfT α (fC xs (chainI r q k)) = true -> xor (α (0, q)) (ipN xs r k) = true
  | 0, r, q, h => by
    have h' : ((α (0, q) || false) && true) = true := h
    cases e : α (0, q) with
    | false => rw [e] at h'; exact Bool.noConfusion h'
    | true => rfl
  | k + 1, r, q, h => by
    have h' : ((!α (0, q + 1) || (cond (xs r) (α (0, 0)) (!α (0, 0)) || false)) &&
      ((!α (0, q + 1) || (cond (xs (r + 1)) (α (0, 0)) (!α (0, 0)) || false)) &&
      ((α (0, q + 1) || (cond (xs r) (α (0, 1)) (!α (0, 1)) || (cond (xs (r + 1)) (α (0, 1)) (!α (0, 1)) || false))) &&
      ((α (0, q) || (α (0, q + 1) || (!α (0, q + 2) || false))) &&
      ((α (0, q) || (!α (0, q + 1) || (α (0, q + 2) || false))) &&
      ((!α (0, q) || (α (0, q + 1) || (α (0, q + 2) || false))) &&
      ((!α (0, q) || (!α (0, q + 1) || (!α (0, q + 2) || false))) &&
        cnfT α (fC xs (chainI (r + 2) (q + 2) k))))))))) = true := h
    rw [hu, hv] at h'
    have st := stepI (α (0, q)) (xs r) (xs (r + 1)) (α (0, q + 1)) (α (0, q + 2)) _ h'
    have ih := sem1 xs α hu hv k (r + 2) (q + 2) st.2.2
    rw [st.2.1, st.1, xassoc] at ih
    exact ih

/-- The values along the chain: z, y_0, z_1, y_1, ... from accumulator z. -/
def valA : (Nat -> Bool) -> Bool -> Nat -> Bool
  | _, z, 0 => z
  | f, _, 1 => f 0 && f 1
  | f, z, i + 2 => valA (fun j => f (j + 2)) (xor z (f 0 && f 1)) i

theorem valA_congr : forall (i : Nat) (f g : Nat -> Bool) (z : Bool), (forall j, f j = g j) -> valA f z i = valA g z i
  | 0, _, _, _, _ => rfl
  | 1, f, g, _, h => by show (f 0 && f 1) = (g 0 && g 1); rw [h 0, h 1]
  | i + 2, f, g, z, h => by
    show valA (fun j => f (j + 2)) (xor z (f 0 && f 1)) i = valA (fun j => g (j + 2)) (xor z (g 0 && g 1)) i
    rw [h 0, h 1]
    exact valA_congr i _ _ _ (fun j => h (j + 2))

/-- **Completeness of the chain.** -/
theorem sem2 (xs : Nat -> Bool) (α : Prod Nat Nat -> Bool) (hu : α (0, 0) = true) (hv : α (0, 1) = false) :
    forall (k r q : Nat) (z : Bool), (forall i, α (0, q + i) = valA (fun j => xs (r + j)) z i) ->
      xor z (ipN xs r k) = true -> cnfT α (fC xs (chainI r q k)) = true
  | 0, r, q, z, H, h => by
    have H0 : α (0, q) = z := H 0
    have h' : xor z false = true := h
    show ((α (0, q) || false) && true) = true
    rw [H0]; cases z with
    | false => exact Bool.noConfusion h'
    | true => rfl
  | k + 1, r, q, z, H, h => by
    have H0 : α (0, q) = z := H 0
    have H1 : α (0, q + 1) = (xs r && xs (r + 1)) := H 1
    have H2 : α (0, q + 2) = xor z (xs r && xs (r + 1)) := H 2
    have Hn : forall i, α (0, q + 2 + i) = valA (fun j => xs (r + 2 + j)) (xor z (xs r && xs (r + 1))) i := by
      intro i
      have e : q + 2 + i = q + (i + 2) := by lib_nat
      rw [e, H (i + 2)]
      show valA (fun j => xs (r + (j + 2))) (xor z (xs (r + 0) && xs (r + 1))) i = _
      exact valA_congr i _ _ _ (fun j => by
        have e2 : r + (j + 2) = r + 2 + j := by lib_nat
        rw [e2])
    have h2 : xor z (xor (xs r && xs (r + 1)) (ipN xs (r + 2) k)) = true := h
    rw [← xassoc] at h2
    have rest := sem2 xs α hu hv k (r + 2) (q + 2) _ Hn h2
    show ((!α (0, q + 1) || (cond (xs r) (α (0, 0)) (!α (0, 0)) || false)) &&
      ((!α (0, q + 1) || (cond (xs (r + 1)) (α (0, 0)) (!α (0, 0)) || false)) &&
      ((α (0, q + 1) || (cond (xs r) (α (0, 1)) (!α (0, 1)) || (cond (xs (r + 1)) (α (0, 1)) (!α (0, 1)) || false))) &&
      ((α (0, q) || (α (0, q + 1) || (!α (0, q + 2) || false))) &&
      ((α (0, q) || (!α (0, q + 1) || (α (0, q + 2) || false))) &&
      ((!α (0, q) || (α (0, q + 1) || (α (0, q + 2) || false))) &&
      ((!α (0, q) || (!α (0, q + 1) || (!α (0, q + 2) || false))) &&
        cnfT α (fC xs (chainI (r + 2) (q + 2) k))))))))) = true
    rw [hu, hv, H0, H1, H2]
    exact stepIT z (xs r) (xs (r + 1)) _ rest

/-- The canonical assignment. -/
def alI (xs : Nat -> Bool) (v : Prod Nat Nat) : Bool :=
  match v.2 with
  | 0 => true
  | 1 => false
  | i + 2 => valA xs false i

theorem sat1 (xs : Nat -> Bool) (m : Nat) (α : Prod Nat Nat -> Bool) (h : cnfT α (fC xs (iT m)) = true) :
    ipN xs 0 m = true := by
  have h' : ((α (0, 0) || false) && ((!α (0, 1) || false) && ((!α (0, 2) || false) &&
      cnfT α (fC xs (chainI 0 2 m))))) = true := h
  have t := three _ _ _ _ h'
  have s := sem1 xs α t.1 t.2.1 m 0 2 t.2.2.2
  rw [t.2.2.1] at s
  cases e : ipN xs 0 m with
  | false => rw [e] at s; exact Bool.noConfusion s
  | true => rfl

theorem sat2 (xs : Nat -> Bool) (m : Nat) (h : ipN xs 0 m = true) : cnfT (alI xs) (fC xs (iT m)) = true := by
  have H : forall i, alI xs (0, 2 + i) = valA (fun j => xs (0 + j)) false i := by
    intro i
    have e : 2 + i = i + 2 := Nat.add_comm 2 i
    show alI xs (0, 2 + i) = _
    rw [e]
    exact valA_congr i _ _ _ (fun j => by rw [Nat.zero_add])
  have h' : xor false (ipN xs 0 m) = true := by rw [h]; rfl
  show ((true || false) && ((!false || false) && ((!false || false) && cnfT (alI xs) (fC xs (chainI 0 2 m))))) = true
  exact sem2 xs (alI xs) rfl rfl m 0 2 false H h'

theorem le_q (q k : Nat) (d : Nat) (hd : d <= 2) : q + d <= q + (k + 1) + (k + 1) := by
  have e : q + (k + 1) + (k + 1) = q + 2 + (k + k) := by lib_nat
  rw [e]; exact Nat.le_trans (Nat.add_le_add_left hd q) (Nat.le_add_right _ _)

theorem le_r (q k : Nat) : q + 2 + k + k <= q + (k + 1) + (k + 1) := by
  have e : q + (k + 1) + (k + 1) = q + 2 + k + k := by lib_nat
  rw [e]; exact Nat.le_refl _

theorem mem2 (P : TLit -> Prop) (a b l : TLit) (ha : P a) (hb : P b) (h : Mem l [a, b]) : P l :=
  match h with
  | Or.inl e => by rw [e]; exact ha
  | Or.inr (Or.inl e) => by rw [e]; exact hb
  | Or.inr (Or.inr hh) => nomatch hh

/-- Every literal of chainI r q k has tag 0 and index at most q + 2k (q >= 1). -/
theorem chainI_bd (q0 : Nat) : forall (k r q : Nat), 1 <= q -> forall c : List TLit, Mem c (chainI r q k) ->
    forall l : TLit, Mem l c -> P0 (q + k + k) l
  | 0, r, q, _, c, hc, l, hl =>
    match hc with
    | Or.inl e => by rw [e] at hl; exact mem1 (P0 (q + 0 + 0)) _ l ⟨rfl, Nat.le_refl _⟩ hl
    | Or.inr hh => nomatch hh
  | k + 1, r, q, hq, c, hc, l, hl => by
    have Z : forall s : Bool, P0 (q + (k + 1) + (k + 1)) (Sum.inl s, (0, q)) := fun s =>
      ⟨rfl, le_q q k 0 (Nat.zero_le 2)⟩
    have Y : forall s : Bool, P0 (q + (k + 1) + (k + 1)) (Sum.inl s, (0, q + 1)) := fun s =>
      ⟨rfl, le_q q k 1 (Nat.le_succ 1)⟩
    have Z' : forall s : Bool, P0 (q + (k + 1) + (k + 1)) (Sum.inl s, (0, q + 2)) := fun s =>
      ⟨rfl, le_q q k 2 (Nat.le_refl 2)⟩
    have U : forall p : Nat, P0 (q + (k + 1) + (k + 1)) (Sum.inr p, (0, 0)) := fun p => ⟨rfl, Nat.zero_le _⟩
    have V : forall p : Nat, P0 (q + (k + 1) + (k + 1)) (Sum.inr p, (0, 1)) := fun p =>
      ⟨rfl, Nat.le_trans hq (le_q q k 0 (Nat.zero_le 2))⟩
    match hc with
    | Or.inl e => rw [e] at hl; exact mem2 _ _ _ l (Y false) (U r) hl
    | Or.inr (Or.inl e) => rw [e] at hl; exact mem2 _ _ _ l (Y false) (U (r + 1)) hl
    | Or.inr (Or.inr (Or.inl e)) => rw [e] at hl; exact mem3 _ _ _ _ l (Y true) (V r) (V (r + 1)) hl
    | Or.inr (Or.inr (Or.inr (Or.inl e))) => rw [e] at hl; exact mem3 _ _ _ _ l (Z true) (Y true) (Z' false) hl
    | Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e)))) => rw [e] at hl; exact mem3 _ _ _ _ l (Z true) (Y false) (Z' true) hl
    | Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e))))) =>
      rw [e] at hl; exact mem3 _ _ _ _ l (Z false) (Y true) (Z' true) hl
    | Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e)))))) =>
      rw [e] at hl; exact mem3 _ _ _ _ l (Z false) (Y false) (Z' false) hl
    | Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hh)))))) =>
      exact bd_mono _ _ (le_r q k) l (chainI_bd q0 k (r + 2) (q + 2) (Nat.le_trans hq (Nat.le_add_right q 2)) c hh l hl)

theorem iT_bd (m : Nat) (c : List TLit) (hc : Mem c (iT m)) (l : TLit) (hl : Mem l c) : P0 (2 + m + m) l := by
  have h2 : 2 <= 2 + m + m := Nat.le_trans (Nat.le_add_right 2 m) (Nat.le_add_right _ m)
  match hc with
  | Or.inl e => rw [e] at hl; exact mem1 _ _ l ⟨rfl, Nat.zero_le _⟩ hl
  | Or.inr (Or.inl e) => rw [e] at hl; exact mem1 _ _ l ⟨rfl, Nat.le_trans (Nat.le_succ 1) h2⟩ hl
  | Or.inr (Or.inr (Or.inl e)) => rw [e] at hl; exact mem1 _ _ l ⟨rfl, h2⟩ hl
  | Or.inr (Or.inr (Or.inr hh)) => exact chainI_bd 0 m 0 2 (Nat.le_succ 1) c hh l hl

/-- **Well-formed** once 2m + 4 <= 2^W. -/
theorem wf_iT (xs : Nat -> Bool) (m W : Nat) (hW : m + m + 4 <= 2 ^ W) : WF W (shiftF (fC xs (iT m))) := by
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
          have b := iT_bd m c0 hc0 l0 hl0
          rw [el, el0]
          have h1 : (LibAccSig3Bin.shiftL (fillLit xs l0)).2.1 = l0.2.1 + 2 := rfl
          have h2 : (LibAccSig3Bin.shiftL (fillLit xs l0)).2.2 = l0.2.2 := rfl
          rw [h1, h2, b.1]
          have e : m + m + 4 = 2 + m + m + 1 + 1 := by lib_nat
          rw [e] at hW
          have h3 : 2 + m + m < 2 ^ W := Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_succ _)) hW
          exact ⟨Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_refl 2) (Nat.le_trans (Nat.le_add_right 2 m)
            (Nat.le_add_right _ m))) h3, Nat.lt_of_le_of_lt b.2 h3⟩

/-- **The Sigma_3 instance of x is in Sig3Lang exactly when IP of x is 1.** -/
theorem sig3_ip (xs : Nat -> Bool) (m W : Nat) (hW : m + m + 4 <= 2 ^ W) :
    (Sig3Lang (encSig3 W (shiftF (fC xs (iT m)))) -> ipN xs 0 m = true) /\
    (ipN xs 0 m = true -> Sig3Lang (encSig3 W (shiftF (fC xs (iT m))))) :=
  ⟨fun ⟨W', f', hwf, he, ht⟩ => by
    have hi := LibAccSig3Bin.enc_inj W W' _ f' (wf_iT xs m W hW) hwf he
    rw [← hi.2] at ht
    match (LibAccSig3Bin.sat_sig3 _).1 ht with
    | ⟨α, hα⟩ => exact sat1 xs m α hα,
   fun h => ⟨W, _, wf_iT xs m W hW, rfl, (LibAccSig3Bin.sat_sig3 _).2 ⟨alI xs, sat2 xs m h⟩⟩⟩

/-- The template of the encoding. -/
def tI (m W : Nat) : List (Sum Bool Nat) :=
  LibAccBinCnf.cst (LibAccSig3Bin.hdr W) ++ LibAccBinCnf.tCnfB W (mapB (mapB LibAccSig3Bin.shT) (iT m))

theorem fill_tI (xs : Nat -> Bool) (m W : Nat) : fill xs (tI m W) = encSig3 W (shiftF (fC xs (iT m))) := by
  rw [tI, LibAccSig3Bin.fill_app, LibAccBinCnf.fill_cst, LibAccBinCnf.fill_cnf, Found.Pnp2464.fill_sh]; rfl

end Found.Pnp2479

#print axioms Found.Pnp2479.stepI
#print axioms Found.Pnp2479.stepIT
#print axioms Found.Pnp2479.sem1
#print axioms Found.Pnp2479.valA_congr
#print axioms Found.Pnp2479.sem2
#print axioms Found.Pnp2479.sat1
#print axioms Found.Pnp2479.sat2
#print axioms Found.Pnp2479.le_q
#print axioms Found.Pnp2479.le_r
#print axioms Found.Pnp2479.mem2
#print axioms Found.Pnp2479.chainI_bd
#print axioms Found.Pnp2479.iT_bd
#print axioms Found.Pnp2479.wf_iT
#print axioms Found.Pnp2479.sig3_ip
#print axioms Found.Pnp2479.fill_tI
