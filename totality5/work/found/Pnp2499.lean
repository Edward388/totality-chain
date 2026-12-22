/-
  T330 piece 2499. found/Pnp2499 -- W37 tool (cc), step 8: AND projects to Sigma_3-SAT.
  Walls avoided: W47 (the projected function is AND, which depth-2 MOD_6 formulas cannot compute cheaply, Pnp2498).
  For m input bits the template aT m forces u = (0, 0) true and has one unit clause [(x_p, u)] per bit, true exactly
  when x_p is (cnfA). The filled CNF is satisfiable exactly when every x_p is true (sat1, sat2), its shifted copy is
  well formed once 4 <= 2^W (wf_aT), so encSig3 W (shiftF (fC x (aT m))) is in Sig3Lang exactly when
  andN x 0 m = true (sig3_and), and the encoding is the fixed template tA m W filled with x (fill_tA).
    * aC, aT, andN, cnfA, sat1, sat2, ac_mem, aT_mem, wf_aT, sig3_and, tA, fill_tA.
  CIC dependence: none.
-/
import found.Pnp2464
namespace Found.Pnp2499
set_option autoImplicit false
open LibAccCoEdCnf (Lit litT clT cnfT)
open LibAccBinCnf (TLit fillB fillLit fill)
open LibAccMcsp (Mem mapB)
open LibAccSig3Bin (Sig3Lang encSig3 shiftF WF)
open Found.Pnp2464 (fC)

/-- One unit clause [(x_p, u)] per bit. -/
def aC : Nat -> Nat -> List (List TLit)
  | _, 0 => []
  | p, k + 1 => [(Sum.inr p, (0, 0))] :: aC (p + 1) k

/-- The AND template: u is true, and every x_p is true. -/
def aT (m : Nat) : List (List TLit) := [(Sum.inl true, (0, 0))] :: aC 0 m

/-- AND of the k bits xs p, ..., xs (p + k - 1). -/
def andN (xs : Nat -> Bool) : Nat -> Nat -> Bool
  | _, 0 => true
  | p, k + 1 => xs p && andN xs (p + 1) k

theorem cnfA (xs : Nat -> Bool) (α : Prod Nat Nat -> Bool) (hu : α (0, 0) = true) :
    forall k p : Nat, cnfT α (fC xs (aC p k)) = andN xs p k
  | 0, _ => rfl
  | k + 1, p => by
    show ((cond (xs p) (α (0, 0)) (!α (0, 0)) || false) && cnfT α (fC xs (aC (p + 1) k))) = (xs p && andN xs (p + 1) k)
    rw [hu, cnfA xs α hu k (p + 1)]
    cases xs p <;> rfl

theorem sat1 (xs : Nat -> Bool) (m : Nat) (α : Prod Nat Nat -> Bool) (h : cnfT α (fC xs (aT m)) = true) :
    andN xs 0 m = true := by
  have h' : ((α (0, 0) || false) && cnfT α (fC xs (aC 0 m))) = true := h
  cases e : α (0, 0) with
  | false => rw [e] at h'; exact nomatch h'
  | true =>
    rw [e, cnfA xs α e m 0] at h'
    cases f : andN xs 0 m with
    | false => rw [f] at h'; exact nomatch h'
    | true => rfl

theorem sat2 (xs : Nat -> Bool) (m : Nat) (h : andN xs 0 m = true) : cnfT (fun _ => true) (fC xs (aT m)) = true := by
  show ((true || false) && cnfT (fun _ => true) (fC xs (aC 0 m))) = true
  rw [cnfA xs (fun _ => true) rfl m 0, h]; rfl

theorem ac_mem : forall (k p : Nat) (c : List TLit), Mem c (aC p k) -> forall l : TLit, Mem l c -> l.2 = (0, 0)
  | 0, _, _, h, _, _ => nomatch h
  | k + 1, p, c, h, l, hl =>
    match h with
    | Or.inl e => by
      rw [e] at hl
      exact match hl with
      | Or.inl e' => by rw [e']
      | Or.inr hh => False.elim hh
    | Or.inr hh => ac_mem k (p + 1) c hh l hl

theorem aT_mem (m : Nat) (c : List TLit) (hc : Mem c (aT m)) (l : TLit) (hl : Mem l c) : l.2 = (0, 0) :=
  match hc with
  | Or.inl e => by
    rw [e] at hl
    exact match hl with
    | Or.inl e' => by rw [e']
    | Or.inr hh => False.elim hh
  | Or.inr hh => ac_mem m 0 c hh l hl

/-- **Well-formed** once 4 <= 2^W. -/
theorem wf_aT (xs : Nat -> Bool) (m W : Nat) (hW : 4 <= 2 ^ W) : WF W (shiftF (fC xs (aT m))) := by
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
          have b := aT_mem m c0 hc0 l0 hl0
          rw [el, el0]
          have h1 : (LibAccSig3Bin.shiftL (fillLit xs l0)).2.1 = l0.2.1 + 2 := rfl
          have h2 : (LibAccSig3Bin.shiftL (fillLit xs l0)).2.2 = l0.2.2 := rfl
          have b1 : l0.2.1 = 0 := congrArg Prod.fst b
          have b2 : l0.2.2 = 0 := congrArg Prod.snd b
          rw [h1, h2, b1, b2]
          have h3 : 2 < 2 ^ W := Nat.lt_of_lt_of_le (Nat.lt_succ_self 2) (Nat.le_trans (Nat.le_succ 3) hW)
          exact ⟨by rw [Nat.zero_add]; exact h3, Nat.lt_of_le_of_lt (Nat.zero_le 2) h3⟩

/-- **The Sigma_3 instance of x is in Sig3Lang exactly when every bit of x is 1.** -/
theorem sig3_and (xs : Nat -> Bool) (m W : Nat) (hW : 4 <= 2 ^ W) :
    (Sig3Lang (encSig3 W (shiftF (fC xs (aT m)))) -> andN xs 0 m = true) /\
    (andN xs 0 m = true -> Sig3Lang (encSig3 W (shiftF (fC xs (aT m))))) :=
  ⟨fun ⟨W', f', hwf, he, ht⟩ => by
    have hi := LibAccSig3Bin.enc_inj W W' _ f' (wf_aT xs m W hW) hwf he
    rw [← hi.2] at ht
    match (LibAccSig3Bin.sat_sig3 _).1 ht with
    | ⟨α, hα⟩ => exact sat1 xs m α hα,
   fun h => ⟨W, _, wf_aT xs m W hW, rfl, (LibAccSig3Bin.sat_sig3 _).2 ⟨fun _ => true, sat2 xs m h⟩⟩⟩

/-- The template of the encoding. -/
def tA (m W : Nat) : List (Sum Bool Nat) :=
  LibAccBinCnf.cst (LibAccSig3Bin.hdr W) ++ LibAccBinCnf.tCnfB W (mapB (mapB LibAccSig3Bin.shT) (aT m))

theorem fill_tA (xs : Nat -> Bool) (m W : Nat) : fill xs (tA m W) = encSig3 W (shiftF (fC xs (aT m))) := by
  rw [tA, LibAccSig3Bin.fill_app, LibAccBinCnf.fill_cst, LibAccBinCnf.fill_cnf, Found.Pnp2464.fill_sh]; rfl

end Found.Pnp2499

#print axioms Found.Pnp2499.cnfA
#print axioms Found.Pnp2499.sat1
#print axioms Found.Pnp2499.sat2
#print axioms Found.Pnp2499.ac_mem
#print axioms Found.Pnp2499.aT_mem
#print axioms Found.Pnp2499.wf_aT
#print axioms Found.Pnp2499.sig3_and
#print axioms Found.Pnp2499.fill_tA
