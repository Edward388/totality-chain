/-
  lib/acc/AccL5Bridge.lean — T46 shared library, P vs NP cell 4 (A3-EW), amplification: the standalone L′ body
  (AccL5Core) equals the library one. Each AccL5Core definition equals its library counterpart (getI_eq, evI_eq',
  cfIL_eq, md_eq, dv_eq, binT_eq, dotB_eq, eqb_eq, eqbB_eq, bitAt_eq, agrH_eq, agreeB_eq, valM_eq, anyS_eq, rvO_eq,
  allBits_eq, walk_eq). The library walk only looks at block positions below B (walk_lt_congr); on them vG5 is the
  library block function (vG5_eq, via getW_cube_bin), so bitG5 = bitGt (bitG5_eq) and chkB5 = chkLBt (chkB5_eq).
  body5_eq: with the tables of F, B = 2^(t+1), tg = tabA q G and jb = getW (cube m) j (j < 2^m), body5 is
  LBody F t q m G K A bs jb.
    getI_eq, lkI_eq, evI_eq', cfIL_eq, md_dv_eq, md_eq, dv_eq, bitN_eq, binT_eq, dotB_eq, eqb_eq, eqbB_eq, bitAt_eq,
    agrH_eq, agreeB_eq, bv_eq, valM_eq, anyS_eq, anySP_congr, rvO_eq, mapC_eq, allBits_eq, walk_eq, walk_lt_congr,
    vG5_eq, bitG5_eq, chkB5_eq, body5_eq
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccL5Core
import lib.acc.AccEasyDec

namespace LibAccL5Bridge
open Found.Pnp815 LibAccEwAF2 LibAccEwSplit LibAccEwAvg LibAccHardExists LibAccEncGBit LibAccFieldTable LibKumTower
open LibAccLBridge LibAccLEncT LibAccEasyL LibAccGetWBin LibAccTabRestrict

theorem getI_eq {T : Type} (z : T) : ∀ (l : List T) (i : Nat), LibAccL5Core.getI z l i = getL z l i
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: l, i + 1 => getI_eq z l i

theorem lkI_eq (T : List (List Nat)) (a b : Nat) : LibAccL5Core.lkI T a b = LibAccChkLBb.lk T a b := by
  show LibAccL5Core.getI 0 (LibAccL5Core.getI [] T a) b = getL 0 (getL [] T a) b
  rw [getI_eq, getI_eq]

theorem evI_eq' (ta tm : List (List Nat)) (i0 x : Nat) :
    ∀ p : List Nat, LibAccL5Core.evI ta tm i0 x p = LibAccChkLBb.evI ta tm i0 x p
  | [] => rfl
  | c :: p => by
    show LibAccL5Core.lkI ta c (LibAccL5Core.lkI tm x (LibAccL5Core.evI ta tm i0 x p)) =
      LibAccChkLBb.lk ta c (LibAccChkLBb.lk tm x (LibAccChkLBb.evI ta tm i0 x p))
    rw [lkI_eq, lkI_eq, evI_eq' ta tm i0 x p]

theorem cfIL_eq (i0 i1 : Nat) : ∀ z : List Bool, LibAccL5Core.cfIL i0 i1 z = LibAccChkLBb.cfIL i0 i1 z
  | [] => rfl
  | b :: z => by
    show LibAccL5Core.cfI i0 i1 b :: LibAccL5Core.cfIL i0 i1 z = LibAccChkLBb.cfI i0 i1 b :: LibAccChkLBb.cfIL i0 i1 z
    rw [cfIL_eq i0 i1 z]
    cases b <;> rfl

theorem md_dv_eq (n : Nat) : ∀ a : Nat, LibAccL5Core.md n a = LibMod.md n a ∧ LibAccL5Core.dv n a = LibMod.dv n a
  | 0 => ⟨rfl, rfl⟩
  | a + 1 => by
    have ih := md_dv_eq n a
    show cond (Nat.beq (LibAccL5Core.md n a + 1) n) 0 (LibAccL5Core.md n a + 1) =
        cond (Nat.beq (LibMod.md n a + 1) n) 0 (LibMod.md n a + 1) ∧
      cond (Nat.beq (LibAccL5Core.md n a + 1) n) (LibAccL5Core.dv n a + 1) (LibAccL5Core.dv n a) =
        cond (Nat.beq (LibMod.md n a + 1) n) (LibMod.dv n a + 1) (LibMod.dv n a)
    rw [ih.1, ih.2]
    exact ⟨rfl, rfl⟩

theorem md_eq (n a : Nat) : LibAccL5Core.md n a = LibMod.md n a := (md_dv_eq n a).1
theorem dv_eq (n a : Nat) : LibAccL5Core.dv n a = LibMod.dv n a := (md_dv_eq n a).2

theorem bitN_eq : ∀ v : Nat, LibAccL5Core.bitN v = LibAccHadAgree.bitN v
  | 0 => rfl
  | _ + 1 => rfl

theorem binT_eq : ∀ t v : Nat, LibAccL5Core.binT t v = LibAccHadAgree.binT t v
  | 0, _ => rfl
  | t + 1, v => by
    show LibAccL5Core.bitN (LibAccL5Core.md 2 v) :: LibAccL5Core.binT t (LibAccL5Core.dv 2 v) =
      LibAccHadAgree.bitN (LibMod.md 2 v) :: LibAccHadAgree.binT t (LibMod.dv 2 v)
    rw [md_eq, dv_eq, bitN_eq, binT_eq t]

theorem dotB_eq : ∀ a b : List Bool, LibAccL5Core.dotB a b = LibAccEwParity.dotB a b
  | [], _ => rfl
  | _ :: _, [] => rfl
  | x :: as, y :: ys => by
    show xor (x && y) (LibAccL5Core.dotB as ys) = xor (x && y) (LibAccEwParity.dotB as ys)
    rw [dotB_eq as ys]

theorem eqb_eq (a b : Bool) : LibAccL5Core.eqb a b = LibAccJohnson1.eqb a b := by cases a <;> cases b <;> rfl
theorem eqbB_eq (a b : Bool) : LibAccL5Core.eqbB a b = LibAccAdvice.eqbB a b := by cases a <;> cases b <;> rfl

theorem bitAt_eq : ∀ (l : List Bool) (i : Nat), LibAccL5Core.bitAt l i = LibAccAdvice.bitAt l i
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: l, i + 1 => bitAt_eq l i

theorem agrH_eq (f g : Nat → Bool) : ∀ (N s : Nat), LibAccL5Core.agrH f g s N = LibAccLChk.agrH f g s N
  | 0, _ => rfl
  | N + 1, s => by
    show LibAccL5Core.eqb (f s) (g s) + LibAccL5Core.agrH f g (s + 1) N =
      LibAccJohnson1.eqb (f s) (g s) + LibAccLChk.agrH f g (s + 1) N
    rw [eqb_eq, agrH_eq f g N (s + 1)]

theorem agreeB_eq : ∀ (A : List Nat) (bs z : List Bool), LibAccL5Core.agreeB A bs z = LibAccLBitAdv.agreeB A bs z
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | i :: A, b :: bs, z => by
    show (LibAccL5Core.eqbB b (LibAccL5Core.bitAt z i) && LibAccL5Core.agreeB A bs z) =
      (LibAccAdvice.eqbB b (LibAccAdvice.bitAt z i) && LibAccLBitAdv.agreeB A bs z)
    rw [eqbB_eq, bitAt_eq, agreeB_eq A bs z]

theorem bv_eq (b : Bool) : LibAccL5Core.bv b = LibAccLBridge.bv b := by cases b <;> rfl

theorem valM_eq : ∀ l : List Bool, LibAccL5Core.valM l = LibAccLBridge.valM l
  | [] => rfl
  | b :: l => by
    show LibAccL5Core.bv b * 2 ^ l.length + LibAccL5Core.valM l = LibAccLBridge.bv b * 2 ^ l.length + LibAccLBridge.valM l
    rw [bv_eq, valM_eq l]

theorem anyS_eq (c : List Bool → Bool) : ∀ ws : List (List Bool), LibAccL5Core.anyS c ws = anySP c ws
  | [] => rfl
  | w :: ws => by
    show (c w || LibAccL5Core.anyS c ws) = (c w || anySP c ws)
    rw [anyS_eq c ws]

theorem anySP_congr (c c' : List Bool → Bool) (h : ∀ w, c w = c' w) : ∀ ws : List (List Bool), anySP c ws = anySP c' ws
  | [] => rfl
  | w :: ws => by
    show (c w || anySP c ws) = (c' w || anySP c' ws)
    rw [h w, anySP_congr c c' h ws]

theorem rvO_eq : ∀ r a : List Bool, LibAccL5Core.rvO r a = LibAccGetWBin.rvO r a
  | [], _ => rfl
  | c :: r, a => rvO_eq r (c :: a)

theorem mapC_eq (b : Bool) : ∀ l : List (List Bool), LibAccL5Core.mapC b l = mapCP b l
  | [] => rfl
  | p :: ps => congrArg ((b :: p) :: ·) (mapC_eq b ps)

theorem allBits_eq : ∀ n : Nat, LibAccL5Core.allBits n = allBitsP n
  | 0 => rfl
  | n + 1 => by
    show LibAccL5Core.mapC false (LibAccL5Core.allBits n) ++ LibAccL5Core.mapC true (LibAccL5Core.allBits n) =
      mapCP false (allBitsP n) ++ mapCP true (allBitsP n)
    rw [mapC_eq, mapC_eq, allBits_eq n]

theorem walk_eq (B : Nat) (v : Nat → Nat → Bool) : ∀ (c s i : Nat),
    LibAccL5Core.walk B v s c i = LibAccChkLBb.walk B v s c i
  | 0, _, _ => rfl
  | c + 1, s, i => by
    show (match Nat.decLt i B with
      | isTrue _ => v s i
      | isFalse _ => LibAccL5Core.walk B v (s + 1) c (i - B)) =
      (match Nat.decLt i B with
      | isTrue _ => v s i
      | isFalse _ => LibAccChkLBb.walk B v (s + 1) c (i - B))
    cases Nat.decLt i B with
    | isTrue _ => rfl
    | isFalse _ => exact walk_eq B v c (s + 1) (i - B)

theorem walk_lt_congr (B : Nat) (v v' : Nat → Nat → Bool) (h : ∀ s i, i < B → v s i = v' s i) :
    ∀ (c s i : Nat), LibAccChkLBb.walk B v s c i = LibAccChkLBb.walk B v' s c i
  | 0, _, _ => rfl
  | c + 1, s, i => by
    show (match Nat.decLt i B with
      | isTrue _ => v s i
      | isFalse _ => LibAccChkLBb.walk B v (s + 1) c (i - B)) =
      (match Nat.decLt i B with
      | isTrue _ => v' s i
      | isFalse _ => LibAccChkLBb.walk B v' (s + 1) c (i - B))
    cases Nat.decLt i B with
    | isTrue hi => exact h s i hi
    | isFalse _ => exact walk_lt_congr B v v' h c (s + 1) (i - B)

theorem vG5_eq (t : Nat) (ta tm : List (List Nat)) (i0 i1 : Nat) (z : List Bool) (r j : Nat) (hj : j < 2 ^ (t + 1)) :
    LibAccL5Core.vG5 t ta tm i0 i1 z r j =
      LibAccEwParity.dotB (getW (cube (t + 1)) j)
        (LibAccHadAgree.binT (t + 1) (LibAccChkLBb.evI ta tm i0 r (LibAccChkLBb.cfIL i0 i1 z))) := by
  show LibAccL5Core.dotB (LibAccL5Core.rvO (LibAccL5Core.binT (t + 1) j) [])
    (LibAccL5Core.binT (t + 1) (LibAccL5Core.evI ta tm i0 r (LibAccL5Core.cfIL i0 i1 z))) = _
  rw [dotB_eq, rvO_eq, binT_eq, binT_eq, evI_eq', cfIL_eq, getW_cube_bin (t + 1) j hj]

theorem bitG5_eq (t N : Nat) (ta tm : List (List Nat)) (i0 i1 : Nat) (z : List Bool) (i : Nat) :
    LibAccL5Core.bitG5 t N (2 ^ (t + 1)) ta tm i0 i1 z i = bitGt t N (2 ^ (t + 1)) ta tm i0 i1 z i := by
  show LibAccL5Core.walk (2 ^ (t + 1)) (LibAccL5Core.vG5 t ta tm i0 i1 z) 0 N i = LibAccChkLBb.walk (2 ^ (t + 1))
    (fun r i => LibAccEwParity.dotB (getW (cube (t + 1)) i)
      (LibAccHadAgree.binT (t + 1) (LibAccChkLBb.evI ta tm i0 r (LibAccChkLBb.cfIL i0 i1 z)))) 0 N i
  rw [walk_eq]
  exact walk_lt_congr _ _ _ (fun s j hj => vG5_eq t ta tm i0 i1 z s j hj) N 0 i

theorem chkB5_eq (t N : Nat) (ta tm : List (List Nat)) (i0 i1 : Nat) (tg : List Bool) (K : Nat) (A : List Nat)
    (bs z : List Bool) :
    LibAccL5Core.chkB5 t N (2 ^ (t + 1)) ta tm i0 i1 tg K A bs z = chkLBt t N (2 ^ (t + 1)) ta tm i0 i1 tg K A bs z := by
  have ha : LibAccL5Core.agrH (LibAccL5Core.bitG5 t N (2 ^ (t + 1)) ta tm i0 i1 z) (LibAccL5Core.bitAt tg) 0 tg.length =
      LibAccLChk.agrH (bitGt t N (2 ^ (t + 1)) ta tm i0 i1 z) (LibAccAdvice.bitAt tg) 0 tg.length := by
    rw [agrH_eq]
    exact LibAccLChk.agrH_congr _ _ _ _ tg.length 0 (fun j _ => bitG5_eq t N ta tm i0 i1 z j)
      (fun j _ => bitAt_eq tg j)
  show (Nat.ble K (LibAccL5Core.agrH (LibAccL5Core.bitG5 t N (2 ^ (t + 1)) ta tm i0 i1 z) (LibAccL5Core.bitAt tg) 0
      tg.length) && LibAccL5Core.agreeB A bs z) = _
  unfold chkLBt
  rw [ha, agreeB_eq]
  cases Nat.ble K (LibAccLChk.agrH (bitGt t N (2 ^ (t + 1)) ta tm i0 i1 z) (LibAccAdvice.bitAt tg) 0 tg.length) with
  | true => rfl
  | false => rfl

section
variable {R : Type} (F : FFData R)

/-- **The standalone L′ body is LBody.** -/
theorem body5_eq (t q m : Nat) (G : AF) (K : Nat) (A : List Nat) (bs : List Bool) (j : Nat) (hj : j < 2 ^ m) :
    LibAccL5Core.body5 t F.els.length (2 ^ (t + 1)) (tabL (addI F) F.els.length) (tabL (mulI F) F.els.length)
      (enc F F.K.zero) (enc F F.K.one) (tabA q G) K A bs (getW (cube m) j) =
      LBody F t q m G K A bs (getW (cube m) j) := by
  unfold LibAccL5Core.body5 LBody
  rw [len_getW_cube m j hj, allBits_eq, anyS_eq]
  exact anySP_congr _ _ (fun z => by rw [chkB5_eq, bitAt_eq, valM_eq]) _

end

end LibAccL5Bridge

#print axioms LibAccL5Bridge.getI_eq
#print axioms LibAccL5Bridge.lkI_eq
#print axioms LibAccL5Bridge.evI_eq'
#print axioms LibAccL5Bridge.cfIL_eq
#print axioms LibAccL5Bridge.md_dv_eq
#print axioms LibAccL5Bridge.md_eq
#print axioms LibAccL5Bridge.dv_eq
#print axioms LibAccL5Bridge.bitN_eq
#print axioms LibAccL5Bridge.binT_eq
#print axioms LibAccL5Bridge.dotB_eq
#print axioms LibAccL5Bridge.eqb_eq
#print axioms LibAccL5Bridge.eqbB_eq
#print axioms LibAccL5Bridge.bitAt_eq
#print axioms LibAccL5Bridge.agrH_eq
#print axioms LibAccL5Bridge.agreeB_eq
#print axioms LibAccL5Bridge.bv_eq
#print axioms LibAccL5Bridge.valM_eq
#print axioms LibAccL5Bridge.anyS_eq
#print axioms LibAccL5Bridge.anySP_congr
#print axioms LibAccL5Bridge.rvO_eq
#print axioms LibAccL5Bridge.mapC_eq
#print axioms LibAccL5Bridge.allBits_eq
#print axioms LibAccL5Bridge.walk_eq
#print axioms LibAccL5Bridge.walk_lt_congr
#print axioms LibAccL5Bridge.vG5_eq
#print axioms LibAccL5Bridge.bitG5_eq
#print axioms LibAccL5Bridge.chkB5_eq
#print axioms LibAccL5Bridge.body5_eq
