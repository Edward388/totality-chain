/-
  T330 piece 2494. found/Pnp2494 -- W37 tool (cc), step 3: OR projects to Sigma_3-SAT.
  Walls avoided: W48 (the projected function is OR, not IP or parity, so the F_4 character count of Pnp2492 applies).
  For m input bits the template oT m has two clauses: u = (0, 0) is forced true, and the clause of the m literals
  (x_p, u), each of which is true exactly when x_p is (clO). The filled CNF is satisfiable exactly when some x_p is true
  (sat1, sat2), its shifted copy is well formed once 4 <= 2^W (wf_oT), so encSig3 W (shiftF (fC x (oT m))) is in
  Sig3Lang exactly when orN x 0 m = true (sig3_or), and the encoding is the fixed template tO m W filled with x
  (fill_tO).
    * oC, oT, orN, clO, sat1, sat2, oc_mem, oT_mem, wf_oT, sig3_or, tO, fill_tO.
  CIC dependence: none.
-/
import found.Pnp2464
namespace Found.Pnp2494
set_option autoImplicit false
open LibAccCoEdCnf (Lit litT clT cnfT)
open LibAccBinCnf (TLit fillB fillLit fill)
open LibAccMcsp (Mem mapB)
open LibAccSig3Bin (Sig3Lang encSig3 shiftF WF)
open Found.Pnp2464 (fC)

/-- The literals (x_p, u), ..., (x_(p+k-1), u). -/
def oC : Nat -> Nat -> List TLit
  | _, 0 => []
  | p, k + 1 => (Sum.inr p, (0, 0)) :: oC (p + 1) k

/-- The OR template: u is true, and one of the x_p is true. -/
def oT (m : Nat) : List (List TLit) := [[(Sum.inl true, (0, 0))], oC 0 m]

/-- OR of the k bits xs p, ..., xs (p + k - 1). -/
def orN (xs : Nat -> Bool) : Nat -> Nat -> Bool
  | _, 0 => false
  | p, k + 1 => xs p || orN xs (p + 1) k

theorem clO (xs : Nat -> Bool) (α : Prod Nat Nat -> Bool) (hu : α (0, 0) = true) :
    forall k p : Nat, clT α (mapB (fillLit xs) (oC p k)) = orN xs p k
  | 0, _ => rfl
  | k + 1, p => by
    show (cond (xs p) (α (0, 0)) (!α (0, 0)) || clT α (mapB (fillLit xs) (oC (p + 1) k))) = (xs p || orN xs (p + 1) k)
    rw [hu, clO xs α hu k (p + 1)]
    cases xs p <;> rfl

theorem sat1 (xs : Nat -> Bool) (m : Nat) (α : Prod Nat Nat -> Bool) (h : cnfT α (fC xs (oT m)) = true) :
    orN xs 0 m = true := by
  have h' : ((α (0, 0) || false) && (clT α (mapB (fillLit xs) (oC 0 m)) && true)) = true := h
  cases e : α (0, 0) with
  | false => rw [e] at h'; exact nomatch h'
  | true =>
    rw [e, clO xs α e m 0] at h'
    cases f : orN xs 0 m with
    | false => rw [f] at h'; exact nomatch h'
    | true => rfl

theorem sat2 (xs : Nat -> Bool) (m : Nat) (h : orN xs 0 m = true) : cnfT (fun _ => true) (fC xs (oT m)) = true := by
  show ((true || false) && (clT (fun _ => true) (mapB (fillLit xs) (oC 0 m)) && true)) = true
  rw [clO xs (fun _ => true) rfl m 0, h]; rfl

theorem oc_mem : forall (k p : Nat) (l : TLit), Mem l (oC p k) -> l.2 = (0, 0)
  | 0, _, _, h => nomatch h
  | k + 1, p, l, h =>
    match h with
    | Or.inl e => by rw [e]
    | Or.inr hh => oc_mem k (p + 1) l hh

theorem oT_mem (m : Nat) (c : List TLit) (hc : Mem c (oT m)) (l : TLit) (hl : Mem l c) : l.2 = (0, 0) :=
  match hc with
  | Or.inl e => by
    rw [e] at hl
    exact match hl with
    | Or.inl e' => by rw [e']
    | Or.inr hh => False.elim hh
  | Or.inr (Or.inl e) => by rw [e] at hl; exact oc_mem m 0 l hl
  | Or.inr (Or.inr hh) => nomatch hh

/-- **Well-formed** once 4 <= 2^W. -/
theorem wf_oT (xs : Nat -> Bool) (m W : Nat) (hW : 4 <= 2 ^ W) : WF W (shiftF (fC xs (oT m))) := by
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
          have b := oT_mem m c0 hc0 l0 hl0
          rw [el, el0]
          have h1 : (LibAccSig3Bin.shiftL (fillLit xs l0)).2.1 = l0.2.1 + 2 := rfl
          have h2 : (LibAccSig3Bin.shiftL (fillLit xs l0)).2.2 = l0.2.2 := rfl
          have b1 : l0.2.1 = 0 := congrArg Prod.fst b
          have b2 : l0.2.2 = 0 := congrArg Prod.snd b
          rw [h1, h2, b1, b2]
          have h3 : 2 < 2 ^ W := Nat.lt_of_lt_of_le (Nat.lt_succ_self 2) (Nat.le_trans (Nat.le_succ 3) hW)
          exact ⟨by rw [Nat.zero_add]; exact h3, Nat.lt_of_le_of_lt (Nat.zero_le 2) h3⟩

/-- **The Sigma_3 instance of x is in Sig3Lang exactly when some bit of x is 1.** -/
theorem sig3_or (xs : Nat -> Bool) (m W : Nat) (hW : 4 <= 2 ^ W) :
    (Sig3Lang (encSig3 W (shiftF (fC xs (oT m)))) -> orN xs 0 m = true) /\
    (orN xs 0 m = true -> Sig3Lang (encSig3 W (shiftF (fC xs (oT m))))) :=
  ⟨fun ⟨W', f', hwf, he, ht⟩ => by
    have hi := LibAccSig3Bin.enc_inj W W' _ f' (wf_oT xs m W hW) hwf he
    rw [← hi.2] at ht
    match (LibAccSig3Bin.sat_sig3 _).1 ht with
    | ⟨α, hα⟩ => exact sat1 xs m α hα,
   fun h => ⟨W, _, wf_oT xs m W hW, rfl, (LibAccSig3Bin.sat_sig3 _).2 ⟨fun _ => true, sat2 xs m h⟩⟩⟩

/-- The template of the encoding. -/
def tO (m W : Nat) : List (Sum Bool Nat) :=
  LibAccBinCnf.cst (LibAccSig3Bin.hdr W) ++ LibAccBinCnf.tCnfB W (mapB (mapB LibAccSig3Bin.shT) (oT m))

theorem fill_tO (xs : Nat -> Bool) (m W : Nat) : fill xs (tO m W) = encSig3 W (shiftF (fC xs (oT m))) := by
  rw [tO, LibAccSig3Bin.fill_app, LibAccBinCnf.fill_cst, LibAccBinCnf.fill_cnf, Found.Pnp2464.fill_sh]; rfl

end Found.Pnp2494

#print axioms Found.Pnp2494.clO
#print axioms Found.Pnp2494.sat1
#print axioms Found.Pnp2494.sat2
#print axioms Found.Pnp2494.oc_mem
#print axioms Found.Pnp2494.oT_mem
#print axioms Found.Pnp2494.wf_oT
#print axioms Found.Pnp2494.sig3_or
#print axioms Found.Pnp2494.fill_tO
