/-
  T330 piece 2551. found/Pnp2551 -- chain 6-7, RedAA step 1: the templates read only the first n input bits.
  In the template of Pnp2550 (header, then the binary CNF template of the shifted OR of the pattern templates), every
  entry that reads an input bit reads a bit j < n (all_Tn): constants come from the header, the binary indices, the
  selector and guard literals and the circuit clauses (cLit); input bits come only from the unit clauses of the
  pattern patL (encF n), whose entries are the bits 0, ..., n - 1 (all_encF, patL_IB). This is the bound that lets
  a formula for sg at the template length be turned into one for the language at length n (Pnp2454-style).
    * IB, AllS, all_app, all_cst, ClS, CnfS, all_tCl, all_tCnf, cnfS_app, cnfS_map, cnfS_guard, AllT, cnfS_glT,
      clS_selT, cnfS_orT, patL_IB, cnfS_units, cnfS_KC, cnfS_tmplK, all_dblT, all_encF, allT_mk, all_Tn, getT_IB.
  CIC dependence: none.
-/
import found.Pnp2550
import lib.acc.AccSatLb
namespace Found.Pnp2551
set_option autoImplicit false
open LibAccCoEdCnf (Lit)
open LibAccMcsp (mapB)
open LibAccBinCnf (TLit cLit cst tLitB tClB tCnfB)
open LibAccSig3Bin (hdr shT)
open Found.Pnp679 (Circ)
open Found.Pnp2533 (tmplK unitsT)
open Found.Pnp2535 (nC nO)
open Found.Pnp2537 (patL encF dblT)
open Found.Pnp2539 (mOf)
open Found.Pnp2547 (guardT glT selT orT renT)
open Found.Pnp2550 (mkTs)

/-- A template entry reads an input bit below n, if any. -/
def IB (n : Nat) : Sum Bool Nat -> Prop
  | .inl _ => True
  | .inr j => j < n

def AllS (n : Nat) : List (Sum Bool Nat) -> Prop
  | [] => True
  | s :: l => IB n s /\ AllS n l

theorem all_app (n : Nat) : forall a b : List (Sum Bool Nat), AllS n a -> AllS n b -> AllS n (a ++ b)
  | [], _, _, hb => hb
  | _ :: a, b, ha, hb => ⟨ha.1, all_app n a b ha.2 hb⟩

theorem all_cst (n : Nat) : forall l : List Bool, AllS n (cst l)
  | [] => trivial
  | _ :: l => ⟨trivial, all_cst n l⟩

def ClS (n : Nat) : List TLit -> Prop
  | [] => True
  | l :: c => IB n l.1 /\ ClS n c

def CnfS (n : Nat) : List (List TLit) -> Prop
  | [] => True
  | c :: f => ClS n c /\ CnfS n f

theorem all_tCl (n W : Nat) : forall c : List TLit, ClS n c -> AllS n (tClB W c)
  | [], _ => ⟨trivial, trivial⟩
  | l :: c, h => ⟨trivial, all_app n (tLitB W l) _ ⟨h.1, all_cst n _⟩ (all_tCl n W c h.2)⟩

theorem all_tCnf (n W : Nat) : forall f : List (List TLit), CnfS n f -> AllS n (tCnfB W f)
  | [], _ => ⟨trivial, trivial⟩
  | c :: f, h => ⟨trivial, all_app n _ _ (all_tCl n W c h.1) (all_tCnf n W f h.2)⟩

theorem cnfS_app (n : Nat) : forall a b : List (List TLit), CnfS n a -> CnfS n b -> CnfS n (a ++ b)
  | [], _, _, hb => hb
  | _ :: a, b, ha, hb => ⟨ha.1, cnfS_app n a b ha.2 hb⟩

theorem clS_map (n : Nat) (g : TLit -> TLit) (hg : forall l, (g l).1 = l.1) : forall c : List TLit, ClS n c -> ClS n (mapB g c)
  | [], _ => trivial
  | l :: c, h => ⟨by rw [hg]; exact h.1, clS_map n g hg c h.2⟩

theorem cnfS_map (n : Nat) (g : TLit -> TLit) (hg : forall l, (g l).1 = l.1) :
    forall f : List (List TLit), CnfS n f -> CnfS n (mapB (mapB g) f)
  | [], _ => trivial
  | c :: f, h => ⟨clS_map n g hg c h.1, cnfS_map n g hg f h.2⟩

theorem cnfS_guard (n t j : Nat) : forall f : List (List TLit), CnfS n f -> CnfS n (guardT t j f)
  | [], _ => trivial
  | _ :: f, h => ⟨⟨trivial, h.1⟩, cnfS_guard n t j f h.2⟩

def AllT (n : Nat) : List (List (List TLit)) -> Prop
  | [] => True
  | T :: Ts => CnfS n T /\ AllT n Ts

theorem cnfS_glT (n t : Nat) : forall (Ts : List (List (List TLit))) (j : Nat), AllT n Ts -> CnfS n (glT t j Ts)
  | [], _, _ => trivial
  | T :: Ts, j, h => cnfS_app n _ _ (cnfS_guard n t j _ (cnfS_map n (renT (4 * j)) (fun _ => rfl) T h.1))
      (cnfS_glT n t Ts (j + 1) h.2)

theorem clS_selT (n t : Nat) : forall (m j : Nat), ClS n (selT t j m)
  | 0, _ => trivial
  | m + 1, j => ⟨trivial, clS_selT n t m (j + 1)⟩

theorem cnfS_orT (n t : Nat) (Ts : List (List (List TLit))) (h : AllT n Ts) : CnfS n (orT t Ts) :=
  ⟨clS_selT n t Ts.length 0, cnfS_glT n t Ts 0 h⟩

theorem patL_IB (n : Nat) : forall (F : List (Sum Bool Nat)) (i : Nat) (s : Sum Bool Nat), AllS n F ->
    patL F i = some s -> IB n s
  | [], _, _, _, h => by cases h
  | s' :: _, 0, s, hF, h => by
    have e : s' = s := Option.some.inj h
    rw [← e]; exact hF.1
  | _ :: F, i + 1, s, hF, h => patL_IB n F i s hF.2 h

theorem cnfS_units (n : Nat) (p : Nat -> Option (Sum Bool Nat)) (hp : forall i s, p i = some s -> IB n s) :
    forall N : Nat, CnfS n (unitsT p N)
  | 0 => trivial
  | i + 1 => by
    show CnfS n (match p i with | none => unitsT p i | some s => [(s, (0, i))] :: unitsT p i)
    have ih := cnfS_units n p hp i
    cases e : p i with
    | none => exact ih
    | some s => exact ⟨⟨hp i s e, trivial⟩, ih⟩

theorem clS_cLit (n : Nat) : forall c : List Lit, ClS n (mapB cLit c)
  | [] => trivial
  | _ :: c => ⟨trivial, clS_cLit n c⟩

theorem cnfS_KC (n : Nat) : forall f : List (List Lit), CnfS n (mapB (mapB cLit) f)
  | [] => trivial
  | c :: f => ⟨clS_cLit n c, cnfS_KC n f⟩

theorem cnfS_tmplK (n : Nat) (C : Circ) (o : Nat) (F : List (Sum Bool Nat)) (hF : AllS n F) (N : Nat) :
    CnfS n (tmplK C o (patL F) N) :=
  cnfS_app n _ _ (cnfS_KC n _) (cnfS_units n _ (fun i s h => patL_IB n F i s hF h) N)

theorem all_dblT (n : Nat) : forall (m k : Nat), k + m <= n -> AllS n (dblT k m)
  | 0, _, _ => trivial
  | m + 1, k, h => ⟨trivial, Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self k)
      (Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le m)) k)) h,
      all_dblT n m (k + 1) (by rw [show k + 1 + m = k + (m + 1) by lib_nat]; exact h)⟩

theorem all_encF (n : Nat) : AllS n (encF n) :=
  all_app n _ _ (all_dblT n n 0 (by rw [Nat.zero_add]; exact Nat.le_refl n)) ⟨trivial, trivial, trivial⟩

theorem allT_mk (n : Nat) : forall (j : Nat) (Cs : List (Prod Circ Nat)), AllT n (mkTs n j Cs)
  | _, [] => trivial
  | j, _ :: Cs => ⟨cnfS_tmplK n _ _ _ (all_encF n) _, allT_mk n (j + 1) Cs⟩

/-- **Every input bit read by the template of length n is below n.** -/
theorem all_Tn (n W t j : Nat) (Cs : List (Prod Circ Nat)) :
    AllS n (cst (hdr W) ++ tCnfB W (mapB (mapB shT) (orT t (mkTs n j Cs)))) :=
  all_app n _ _ (all_cst n _) (all_tCnf n W _ (cnfS_map n shT (fun _ => rfl) _ (cnfS_orT n t _ (allT_mk n j Cs))))

theorem getT_IB (n : Nat) : forall (T : List (Sum Bool Nat)) (i : Nat), AllS n T -> IB n (LibAccSatLb.getT T i)
  | [], _, _ => trivial
  | _ :: _, 0, h => h.1
  | _ :: T, i + 1, h => getT_IB n T i h.2

end Found.Pnp2551

#print axioms Found.Pnp2551.all_app
#print axioms Found.Pnp2551.all_cst
#print axioms Found.Pnp2551.all_tCl
#print axioms Found.Pnp2551.all_tCnf
#print axioms Found.Pnp2551.cnfS_app
#print axioms Found.Pnp2551.clS_map
#print axioms Found.Pnp2551.cnfS_map
#print axioms Found.Pnp2551.cnfS_guard
#print axioms Found.Pnp2551.cnfS_glT
#print axioms Found.Pnp2551.clS_selT
#print axioms Found.Pnp2551.cnfS_orT
#print axioms Found.Pnp2551.patL_IB
#print axioms Found.Pnp2551.cnfS_units
#print axioms Found.Pnp2551.clS_cLit
#print axioms Found.Pnp2551.cnfS_KC
#print axioms Found.Pnp2551.cnfS_tmplK
#print axioms Found.Pnp2551.all_dblT
#print axioms Found.Pnp2551.all_encF
#print axioms Found.Pnp2551.allT_mk
#print axioms Found.Pnp2551.all_Tn
#print axioms Found.Pnp2551.getT_IB
