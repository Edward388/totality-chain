/-
  lang/WRootsC — lang/WRootPick.w_roots with root sequences given only for the indices below n (LGL P2d-0, T4, K7c,
  MG9d-3c-3h, toward Tower.galois: the conjugate root sequences lang/ConjBoth.rsT are root sequences for i < n
  only). Extending r by the sequence of index 0 (rext, cond on Nat.blt) gives root sequences at every index
  (rext_root), equal to r below n (rext_lt), so the samples over an index list ix below n are the same
  (map_mem_congr) and w_roots applies (w_roots_c).
    ble_true, le_of_ble, rext, rext_root, rext_lt, map_mem_congr, w_roots_c
  Lean 4 core plus lang/WRootPick; proofs by hand, no axioms.
-/
import lang.WRootPick

namespace WRootsC

open DetChain LibRing
open LibInt (intR)
open LibPoly (ev)
open Found.Mot57 (coef)
open Found.Mot60 (ZTest PolT mk polRing)
open PolQuotZ (QT qRing qred)
open AdjRootZ (iota)
open LocDich (intZT)
open LocFirst (Mn HB)
open HSplitC (AllPair)
open HSplitD (tri)
open FiltCount (filt)
open RootFix (pT)
open RootDichM (pm2)
open MonicD (MonicD firstN)
open WPickC (GwL BqL)

theorem ble_true : ∀ a b : Nat, a ≤ b → Nat.ble a b = true
  | 0, _, _ => rfl
  | a + 1, 0, h => (Nat.not_succ_le_zero a h).elim
  | a + 1, b + 1, h => ble_true a b (Nat.le_of_succ_le_succ h)

theorem le_of_ble : ∀ a b : Nat, Nat.ble a b = true → a ≤ b
  | 0, b, _ => Nat.zero_le b
  | _ + 1, 0, h => Bool.noConfusion h
  | a + 1, b + 1, h => Nat.succ_le_succ (le_of_ble a b h)

/-- r below n, the sequence of index 0 above. -/
def rext (n : Nat) (r : Nat → Nat → List Int) (i : Nat) : Nat → List Int := cond (Nat.blt i n) (r i) (r 0)

theorem rext_root (L : Nat) (H G : List Int) (n : Nat) (r : Nat → Nat → List Int) (hn : 0 < n)
    (hr : ∀ i, i < n → AlgClos.RootSeq L H G (r i)) (i : Nat) : AlgClos.RootSeq L H G (rext n r i) := by
  show AlgClos.RootSeq L H G (cond (Nat.blt i n) (r i) (r 0))
  cases h : Nat.blt i n with
  | true => exact hr i (le_of_ble (i + 1) n h)
  | false => exact hr 0 hn

theorem rext_lt (n : Nat) (r : Nat → Nat → List Int) (i : Nat) (hi : i < n) : rext n r i = r i :=
  congrArg (fun b => cond b (r i) (r 0)) (ble_true (i + 1) n hi)

theorem map_mem_congr {A B : Type} (f f' : A → B) : ∀ l : List A, (∀ x, x ∈ l → f x = f' x) → l.map f = l.map f'
  | [], _ => rfl
  | a :: l, h => by
    show f a :: l.map f = f' a :: l.map f'
    rw [h a (List.Mem.head _), map_mem_congr f f' l (fun x hx => h x (List.Mem.tail _ hx))]

/-- **w_roots with root sequences below n only.** -/
theorem w_roots_c (j : Nat) (hpr : ∀ d, FTAChain.Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1) (g p : List Int)
    (hI : ResField.Irr (ZMod.ring (j + 1)) (ZpField.zpField j hpr) (p.map (IntRed.rho (j + 1)).f))
    (f' : Nat) (hφ : MonicD intR (p ++ [intR.one]) (f' + 1)) (e' : Nat) (hdeg : (e' + 1) * (f' + 1) ≤ g.length)
    (F U V W : QT intR intZT g)
    (hG : (qRing intR intZT g).add
      (pw (qRing intR intZT g) (qred intR intZT g (mk intR intZT (p ++ [intR.one]))) (e' + 1))
      ((qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat (j + 1 + 1))) F) = (qRing intR intZT g).zero)
    (hB : (qRing intR intZT g).add ((qRing intR intZT g).mul F U)
      ((qRing intR intZT g).mul (qred intR intZT g (mk intR intZT (p ++ [intR.one]))) V)
      = (qRing intR intZT g).add (qRing intR intZT g).one ((qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat (j + 1 + 1))) W))
    (hg : 1 ≤ g.length) (Zq : ZTest (qRing intR intZT g)) (d cG cB a c : Nat)
    (H w0 : List Int) (b e1 : PolT intR intZT) (δ n dq : Nat) (hK : δ + δ + 1 + n = cG + 0 + 1 + (cB + 0 + 1) + c)
    (hH : mk intR intZT H = (polRing intR intZT).add ((polRing intR intZT).mul (mk intR intZT (w0 ++ [intR.one])) b)
      ((polRing intR intZT).mul (mk intR intZT [Mn j δ n]) e1))
    (hm : MonicD intR H (dq + w0.length))
    (r : Nat → Nat → List Int) (nc : Nat) (hn : 0 < nc) (hr : ∀ i, i < nc → AlgClos.RootSeq (j + 2) H (g ++ [intR.one]) (r i))
    (ix : List Nat) (hix : ∀ i, i ∈ ix → i < nc)
    (hab : w0.length + dq = (ix.map fun i => qred intR intZT g (mk intR intZT (r i (cG + 0 + 1 + (cB + 0 + 1) + a)))).length)
    (hcP : Exists fun t : Nat => pm2 j (cG + 0) + 1 + 1 = (j + 2) ^ ((d + 1) ^ tri (GwL g w0).length) * t)
    (hcQ : Exists fun t : Nat => pm2 j (cB + 0) + 1 + 1 = (j + 2) ^ ((d + 1) ^ tri (BqL g H w0 dq).length) * t)
    (hlG : AllPair (qRing intR intZT g) ((iota intR intZT g).f (Int.ofNat ((j + 2) ^ ((d + 1) ^ tri (GwL g w0).length))))
      ((iota intR intZT g).f (Int.ofNat (d + 1))) (ix.map fun i => qred intR intZT g (mk intR intZT (r i (cG + 0 + 1 + (cB + 0 + 1) + a)))))
    (hlB : AllPair (qRing intR intZT g) ((iota intR intZT g).f (Int.ofNat ((j + 2) ^ ((d + 1) ^ tri (BqL g H w0 dq).length))))
      ((iota intR intZT g).f (Int.ofNat (d + 1))) (ix.map fun i => qred intR intZT g (mk intR intZT (r i (cG + 0 + 1 + (cB + 0 + 1) + a)))))
    (hp : ∀ d, d ∣ (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1) (wd : Nat) (hnd : FTAChain.Dv (j + 1 + 1) wd → False)
    (Aw Bw Ew : List Int) (hBw : HB j δ wd (w0 ++ [intR.one]) Aw Bw Ew)
    (hR : Exists fun t : Nat => (j + 2) ^ ((d + 1) ^ tri (GwL g w0).length) = (j + 1 + 1) ^ (δ + δ + 1) * t) :
    (filt (pT (fun _ => pm2 j (cG + 0)) g (GwL g w0) 0) (ix.map fun i => qred intR intZT g (mk intR intZT (r i (cG + 0 + 1 + (cB + 0 + 1) + a))))).length = w0.length ∧
      ∀ x, x ∈ (ix.map fun i => qred intR intZT g (mk intR intZT (r i (cG + 0 + 1 + (cB + 0 + 1) + a)))) → pT (fun _ => pm2 j (cG + 0)) g (GwL g w0) 0 x = true →
        Exists fun r : Nat → List Int => AlgClos.RootSeq (j + 1 + 1) (w0 ++ [intR.one]) (g ++ [intR.one]) r ∧ r 0 = x.1.1 := by
  have e : (ix.map fun i => qred intR intZT g (mk intR intZT (rext nc r i (cG + 0 + 1 + (cB + 0 + 1) + a)))) = (ix.map fun i => qred intR intZT g (mk intR intZT (r i (cG + 0 + 1 + (cB + 0 + 1) + a)))) :=
    map_mem_congr _ _ ix (fun i hi =>
      congrArg (fun s : Nat → List Int => qred intR intZT g (mk intR intZT (s (cG + 0 + 1 + (cB + 0 + 1) + a))))
        (rext_lt nc r i (hix i hi)))
  have hab' := hab
  have hlG' := hlG
  have hlB' := hlB
  rw [← e] at hab' hlG' hlB'
  have h := WRootPick.w_roots j hpr g p hI f' hφ e' hdeg F U V W hG hB hg Zq d cG cB a c H w0 b e1 δ n dq hK hH hm (rext nc r) (rext_root (j + 2) H (g ++ [intR.one]) nc r hn hr) ix hab' hcP hcQ hlG' hlB' hp wd hnd Aw Bw Ew hBw hR
  rw [e] at h
  exact h

end WRootsC

#print axioms WRootsC.ble_true
#print axioms WRootsC.le_of_ble
#print axioms WRootsC.rext
#print axioms WRootsC.rext_root
#print axioms WRootsC.rext_lt
#print axioms WRootsC.map_mem_congr
#print axioms WRootsC.w_roots_c
