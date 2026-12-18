/-
  T330 piece 1786. found/Pnp1786 -- the read relation of block values (route (a)-2, PNP_MAP note 91
  progress 437, completeness step H9b3): RdV k a b says two block values have the same pc and the same
  cell reads of every register below k. Related values pointwise give lists with the same reads
  (rd_look, ReadEq of Pnp1741), so F2 at a block j + 1 is invariant under RdV (f2_rdv, through
  f2_read of Pnp1784), the hypothesis hF of qc_move (Pnp1785). RdV is reflexive (rdv_refl), and the
  table value of node 0 is related to the block-0 value of the delayed run (rdv0): its pc entry is 0
  (zero pc cells, pc0_zero of Pnp1782) and its output cells are zero bits, read as unknown like the
  empty outputs (nthC_zero, Pnp1778), the hypothesis hR0 of qc_move.

  RdV, rdv_refl, rd_look, f2_rdv, rdv0.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1784
import found.Pnp1785
import found.Pnp1782
import found.Pnp1479

namespace Found.Pnp1786

set_option autoImplicit false

open Found.Pnp20 (Cfg)
open Found.Pnp774 (IIns binV)
open Found.Pnp690 (look)
open Found.Pnp731 (nthC)
open Found.Pnp741 (nthA)
open Found.Pnp743 (Val v0 nthLL gLL)
open Found.Pnp752 (V2 mapFst)
open Found.Pnp1256 (ProgOK)
open Found.Pnp1261 (F2)
open Found.Pnp1741 (ReadEq)

/-- Same pc and same cell reads of the registers below k. -/
def RdV (k : Nat) (a b : V2) : Prop :=
  a.1.1 = b.1.1 /\ forall r i, r < k -> nthC (nthLL a.1.2 r) i = nthC (nthLL b.1.2 r) i

theorem rdv_refl (k : Nat) (a : V2) : RdV k a a := ⟨rfl, fun _ _ _ => rfl⟩

theorem rd_nth (k : Nat) (f f' : Nat -> V2) : forall (is : List Nat), (forall i, i ∈ is -> RdV k (f i) (f' i)) ->
    forall t, (nthA v0 (mapFst (look f is)) t).1 = (nthA v0 (mapFst (look f' is)) t).1 /\
      forall r i, r < k -> nthC (nthLL (nthA v0 (mapFst (look f is)) t).2 r) i =
        nthC (nthLL (nthA v0 (mapFst (look f' is)) t).2 r) i
  | [], _, _ => ⟨rfl, fun _ _ _ => rfl⟩
  | x :: _, h, 0 => h x (List.Mem.head _)
  | _ :: is, h, t + 1 => rd_nth k f f' is (fun i hi => h i (List.Mem.tail _ hi)) t

theorem rd_look (k : Nat) (f f' : Nat -> V2) (is : List Nat) (h : forall i, i ∈ is -> RdV k (f i) (f' i)) :
    ReadEq k (mapFst (look f is)) (mapFst (look f' is)) :=
  ⟨(rd_nth k f f' is h 0).1, fun t r i hr => (rd_nth k f f' is h t).2 r i hr⟩

theorem f2_rdv (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b sz : Nat) (c : Cfg) (k : Nat)
    (hok : ProgOK mw xw p k) (H : Nat -> List (Prod Nat Nat)) (j : Nat) (f f' : Nat -> V2) (is : List Nat)
    (h : forall i, i ∈ is -> RdV k (f i) (f' i)) :
    F2 mw xw p b sz c k H (j + 1) (look f is) = F2 mw xw p b sz c k H (j + 1) (look f' is) :=
  Found.Pnp1784.f2_read mw xw p b sz c k hok H j _ _ (rd_look k f f' is h)

theorem rdv0 (xs : List (List Bool)) (kk W K : Nat) (Ps : Nat -> List Bool) (ps : List Bool)
    (skT : Nat -> List (Prod Nat Nat)) (b : V2)
    (hb1 : b.1.1 = 0) (hb2 : forall r i, r < K -> nthC (nthLL b.1.2 r) i = none)
    (hpc : Found.Pnp1354.allF (Found.Pnp1289.rdL xs kk (binV (Found.Pnp1294.rA ps [])) W []) = true)
    (hz : forall r, r < K -> Found.Pnp1354.allF (Found.Pnp1289.rdL xs kk (binV (Found.Pnp1294.rA (Ps r) [])) W []) = true) :
    RdV K (Found.Pnp1479.tv xs kk W K Ps (Found.Pnp1502.pcTab xs kk W ps) skT 0) b := by
  refine ⟨(Found.Pnp1782.pc0_zero xs kk W ps hpc).trans hb1.symm, fun r i hr => ?_⟩
  show nthC (nthLL (gLL (Found.Pnp1479.tvF xs kk W Ps 0) K) r) i = _
  rw [Found.Pnp743.nthLL_gLL _ K r hr, hb2 r i hr]
  show nthC (Found.Pnp1338.decC (Found.Pnp1289.rdL xs kk (binV (Found.Pnp1294.rA (Ps r) (Found.Pnp1385.bitsW W 0))) W [])) i = none
  have e : binV (Found.Pnp1294.rA (Ps r) (Found.Pnp1385.bitsW W 0)) = binV (Found.Pnp1294.rA (Ps r) []) := by
    rw [Found.Pnp1343.binV_rA (Ps r) (Found.Pnp1385.bitsW W 0), Found.Pnp1343.binV_rA (Ps r) [],
      Found.Pnp1782.binV_bitsW0 W]
    rfl
  rw [e]
  exact Found.Pnp1778.nthC_zero _ (hz r hr) i

end Found.Pnp1786

#print axioms Found.Pnp1786.rdv_refl
#print axioms Found.Pnp1786.rd_nth
#print axioms Found.Pnp1786.rd_look
#print axioms Found.Pnp1786.f2_rdv
#print axioms Found.Pnp1786.rdv0
