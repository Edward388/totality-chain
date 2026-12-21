/-
  T330 piece 2256. found/Pnp2256 -- the gap theorem for the Cook-Levin CNF of a machine with the proof
  given as a point-value oracle (gap reduction, window 5 side, assembled).

  The verifier runs the three sum-check tests (Boolean value, step windows, units; Pnp2251) and reads the
  table only through self-corrected readings of the oracle O (Pnp2253-2255); ocnt counts the accepted
  (weight, random point, direction) triples of a test. Yes side (orc_yes): if an assignment satisfies the
  CNF, the honest oracle mleR (tbOf s) with the honest prover passes every test at every triple. No side
  (orc_no): if no assignment satisfies the CNF and O is close to a polynomial P with DegLe d (at most B points
  where O differs from P; window 4 supplies such P from the line test), then in one of the three tests the
  accepted triples, times |els|, number at most the sum-check gap bound times |els|^F plus the read errors
  |els|^(2m) |c| |ts| B |els|.
    * ocnt, allP_len, ar_fin, orc_one, orc_yes, orc_no.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2255

namespace Found.Pnp2256

set_option autoImplicit false

open DetChain
open LibPoly (Dist)
open Found.Pnp8 (cnfv)
open Found.Pnp9 (V)
open Found.Pnp11 (full)
open Found.Pnp2225 (embB)
open Found.Pnp2226 (mleR)
open Found.Pnp2228 (sumN cnt PwNe sumN_congr)
open Found.Pnp2231 (accS acnt)
open Found.Pnp2233 (PerVar)
open Found.Pnp2234 (AllP)
open Found.Pnp2238 (honest)
open Found.Pnp2239 (tsum tsum_mono_len acnt_tsum)
open Found.Pnp2240 (Wb)
open Found.Pnp2241 (famL)
open Found.Pnp2242 (tbOf)
open Found.Pnp2243 (sgnI posI)
open Found.Pnp2244 (MP evM DegLe)
open Found.Pnp2245 (clQ famG allP_famL')
open Found.Pnp2246 (Bt)
open Found.Pnp2248 (usgn upos)
open Found.Pnp2249 (InRange)
open Found.Pnp2250 (pinU fullU)
open Found.Pnp2251 (tm_gap_yes tm_gap_no)
open Found.Pnp2252 (Complete eqR)
open Found.Pnp2253 (scr)
open Found.Pnp2254 (or_sound)
open Found.Pnp2255 (or_complete btCs btCs_len bt_acc)

variable {R : Type} (K : CRing R)

/-- Accepted (weight, random point, direction) triples of the oracle verifier on the clause list cs. -/
def ocnt (deq : R -> Bool) (inv : R -> R) (O : List R -> R) (ts els : List R) (F dv m : Nat)
    (cs : List ((List R -> R) × List (List R -> R))) (Pv : List R -> List R -> List R) : Nat :=
  tsum els m (fun beta => tsum els m (fun rs => tsum els F (fun h =>
    cnt (accS K deq dv m (Wb K (clQ K (fun z => scr K inv O z h ts) cs) beta) (Pv beta) K.zero rs))))

theorem allP_len (m L : Nat) : forall cs : List ((List R -> R) × List (List R -> R)),
    AllP (fun l => PerVar K 1 m l.1 /\ AllP (PerVar K 1 m) l.2 /\ l.2.length = L) cs -> forall l, l ∈ cs -> l.2.length = L
  | [], _, _, h => nomatch h
  | _ :: cs, h, l, hl => by
    cases hl with
    | head => exact h.1.2.2
    | tail _ t => exact allP_len m L cs h.2 l t

theorem ar_fin (X Y E a b c : Nat) (h1 : X <= Y * a + E) (h2 : Y * b <= c) : X * b <= c * a + E * b := by
  have e : (Y * a + E) * b = Y * b * a + E * b := by lib_nat
  refine Nat.le_trans (Nat.mul_le_mul_right b h1) ?_
  rw [e]
  exact Nat.add_le_add_right (Nat.mul_le_mul_right a h2) _

/-- One test: the oracle count is bounded through the P-verifier count. -/
theorem orc_one (hK : NoZD K) (h10 : Not (K.one = K.zero)) (inv : R -> R)
    (hinv : forall a, Not (a = K.zero) -> K.mul (inv a) a = K.one)
    (deq : R -> Bool) (hdeq : forall a, deq a = true <-> a = K.zero) (els : List R) (hc : Complete els) (hp : PwNe els)
    (d F dv m : Nat) (P : MP R F) (hP : DegLe (R := R) d F P) (O : List R -> R) (ts : List R)
    (hd : Dist ts) (hl : ts.length = F * (d + 1) + 1) (hts : forall t, t ∈ ts -> K.mul (inv t) t = K.one) (B : Nat)
    (hB : tsum els F (fun x => cnt (!(eqR K deq (O x) (evM K F P x)))) <= B)
    (cs : List ((List R -> R) × List (List R -> R))) (hcs : forall l, l ∈ cs -> l.2.length = F)
    (W : List R -> R) (hW : forall rs : List R, rs.length = m -> clQ K (evM K F P) cs rs = W rs)
    (Pv : List R -> List R -> List R) (bnd : Nat)
    (hg : tsum els m (fun beta => acnt els m (accS K deq dv m (Wb K W beta) (Pv beta) K.zero)) * els.length <= bnd) :
    ocnt K deq inv O ts els F dv m cs Pv * els.length <=
      bnd * els.length ^ F + els.length ^ m * (els.length ^ m * (cs.length * (ts.length * B))) * els.length := by
  have hs := or_sound K hK h10 inv hinv deq hdeq els hc hp d F dv m P hP O ts hd hl hts cs hcs Pv
  have hY : tsum els m (fun beta => tsum els m (fun rs => cnt (accS K deq dv m (Wb K (clQ K (evM K F P) cs) beta) (Pv beta) K.zero rs))) <=
      tsum els m (fun beta => acnt els m (accS K deq dv m (Wb K W beta) (Pv beta) K.zero)) :=
    tsum_mono_len els m _ _ (fun beta _ => by
      rw [acnt_tsum]
      exact tsum_mono_len els m _ _ (fun rs hr => Nat.le_of_eq (by
        rw [Found.Pnp2254.accS_pt K deq dv m (Wb K W beta) (Wb K (clQ K (evM K F P) cs) beta) (Pv beta) K.zero rs hr
          (by show K.mul _ (clQ K (evM K F P) cs rs) = K.mul _ (W rs); rw [hW rs hr])])))
  have hE : els.length ^ m * (els.length ^ m * (cs.length * (ts.length *
      tsum els F (fun x => cnt (!(eqR K deq (O x) (evM K F P x))))))) <=
      els.length ^ m * (els.length ^ m * (cs.length * (ts.length * B))) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hB)))
  exact ar_fin _ _ _ _ _ _ (Nat.le_trans hs (Nat.add_le_add (Nat.mul_le_mul_right _ hY) hE)) hg

/-- Yes side: the honest oracle and prover pass every test at every triple. -/
theorem orc_yes (hK : NoZD K) (h10 : Not (K.one = K.zero)) (inv : R -> R)
    (hinv : forall a, Not (a = K.zero) -> K.mul (inv a) a = K.one)
    (deq : R -> Bool) (hdeq : forall a, deq a = true <-> a = K.zero)
    (delta : List Bool -> Nat -> Bool) (LT LW LK LU k W T d : Nat) (hd1 : 1 <= d)
    (hT0 : 0 < T) (hW0 : 0 < W) (hk0 : 0 < k) (hT : T < 2 ^ LT) (hW : W < 2 ^ LW) (hk : k <= 2 ^ LK)
    (ps : List (Nat × (Nat × Bool))) (hp : InRange LT LW LK (pinU ps))
    (pw pb pu ts : List R) (hdw : Dist pw) (hdb : Dist pb) (hdu : Dist pu) (hdt : Dist ts)
    (hlw : pw.length = 1 + (k + (k + k) + 1) * (1 + (LT + (LW + LK)) * (d + 1)) + 1)
    (hlb : pb.length = 1 + (d + d) + 1) (hlu : pu.length = 1 + 1 * (1 + (LT + (LW + LK)) * (d + 1)) + 1)
    (hlt : ts.length = (LT + (LW + LK)) * (d + 1) + 1)
    (s : V -> Bool) (hs : cnfv s (full delta k W T ps) = true) (beta rs h : List R) (hh : h.length = LT + (LW + LK)) :
    (rs.length = LT + (LW + LK) + (k + (k + k)) ->
      accS K deq (1 + (k + (k + k) + 1) * (1 + (LT + (LW + LK)) * (d + 1))) (LT + (LW + LK) + (k + (k + k)))
        (Wb K (clQ K (fun z => scr K inv (mleR K (LT + (LW + LK)) (fun z => embB K (tbOf LT LW s z))) z h ts)
          (famL K (LT + (LW + LK) + (k + (k + k))) (LT + (LW + LK)) (sgnI delta LT LW LK k W T) (posI LT LW LK k W T) (k + (k + k) + 1))) beta)
        (honest K inv pw (LT + (LW + LK) + (k + (k + k)))
          (Wb K (famG K (LT + (LW + LK) + (k + (k + k))) (LT + (LW + LK)) (sgnI delta LT LW LK k W T) (posI LT LW LK k W T)
            (mleR K (LT + (LW + LK)) (fun z => embB K (tbOf LT LW s z))) (k + (k + k) + 1)) beta))
        K.zero rs = true) /\
    (rs.length = LT + (LW + LK) ->
      accS K deq (1 + (d + d)) (LT + (LW + LK))
        (Wb K (clQ K (fun z => scr K inv (mleR K (LT + (LW + LK)) (fun z => embB K (tbOf LT LW s z))) z h ts) (btCs K (LT + (LW + LK)))) beta)
        (honest K inv pb (LT + (LW + LK)) (Wb K (Bt K (mleR K (LT + (LW + LK)) (fun z => embB K (tbOf LT LW s z)))) beta))
        K.zero rs = true) /\
    (rs.length = LU ->
      accS K deq (1 + 1 * (1 + (LT + (LW + LK)) * (d + 1))) LU
        (Wb K (clQ K (fun z => scr K inv (mleR K (LT + (LW + LK)) (fun z => embB K (tbOf LT LW s z))) z h ts)
          (famL K LU (LT + (LW + LK)) (usgn (fullU k W T ps)) (upos LT LW LK (fullU k W T ps)) 1)) beta)
        (honest K inv pu LU
          (Wb K (famG K LU (LT + (LW + LK)) (usgn (fullU k W T ps)) (upos LT LW LK (fullU k W T ps))
            (mleR K (LT + (LW + LK)) (fun z => embB K (tbOf LT LW s z))) 1) beta))
        K.zero rs = true) := by
  have g := tm_gap_yes K hK h10 inv hinv deq hdeq delta LT LW LK LU k W T d hd1 hT0 hW0 hk0 hT hW hk ps hp pw pb pu
    hdw hdb hdu hlw hlb hlu s hs beta rs
  refine And.intro (fun hr => ?_) (And.intro (fun hr => ?_) (fun hr => ?_))
  · rw [or_complete K hK h10 inv hinv deq d _ _ _ _ ts hdt hlt _
      (allP_len K _ _ _ (allP_famL' K _ _ _ _ _)) beta _ rs h hr hh]
    exact g.1 hr
  · rw [or_complete K hK h10 inv hinv deq d _ _ _ _ ts hdt hlt _ (btCs_len K _) beta _ rs h hr hh,
      bt_acc K deq _ _ _ beta _ rs hr]
    exact g.2.1 hr
  · rw [or_complete K hK h10 inv hinv deq d _ _ _ _ ts hdt hlt _
      (allP_len K _ _ _ (allP_famL' K _ _ _ _ _)) beta _ rs h hr hh]
    exact g.2.2 hr

/-- No side: no accepting tableau and O close to a low-degree P: one test accepts few triples. -/
theorem orc_no (hK : NoZD K) (h10 : Not (K.one = K.zero)) (inv : R -> R)
    (hinv : forall a, Not (a = K.zero) -> K.mul (inv a) a = K.one)
    (deq : R -> Bool) (hdeq : forall a, deq a = true <-> a = K.zero) (els : List R) (hc : Complete els) (hpw : PwNe els)
    (delta : List Bool -> Nat -> Bool) (LT LW LK LU k W T d : Nat)
    (hT : T <= 2 ^ LT) (hW : W <= 2 ^ LW) (hk : k <= 2 ^ LK) (ps : List (Nat × (Nat × Bool)))
    (hLU : (fullU k W T ps).length <= 2 ^ LU)
    (hno : forall s : V -> Bool, cnfv s (full delta k W T ps) = true -> False)
    (O : List R -> R) (P : MP R (LT + (LW + LK))) (hP : DegLe (R := R) d (LT + (LW + LK)) P) (B : Nat)
    (hB : tsum els (LT + (LW + LK)) (fun x => cnt (!(eqR K deq (O x) (evM K (LT + (LW + LK)) P x)))) <= B)
    (ts : List R) (hdt : Dist ts) (hlt : ts.length = (LT + (LW + LK)) * (d + 1) + 1)
    (hts : forall t, t ∈ ts -> K.mul (inv t) t = K.one)
    (Pw Pb Pu : List R -> List R -> List R) :
    ocnt K deq inv O ts els (LT + (LW + LK)) (1 + (d + d)) (LT + (LW + LK)) (btCs K (LT + (LW + LK))) Pb * els.length <=
      ((LT + (LW + LK)) * (1 + (d + d)) + (LT + (LW + LK))) * (els.length ^ (LT + (LW + LK)) * els.length ^ (LT + (LW + LK))) *
          els.length ^ (LT + (LW + LK)) +
        els.length ^ (LT + (LW + LK)) * (els.length ^ (LT + (LW + LK)) * (2 * (ts.length * B))) * els.length
    \/
    ocnt K deq inv O ts els (LT + (LW + LK)) (1 + (k + (k + k) + 1) * (1 + (LT + (LW + LK)) * (d + 1))) (LT + (LW + LK) + (k + (k + k)))
        (famL K (LT + (LW + LK) + (k + (k + k))) (LT + (LW + LK)) (sgnI delta LT LW LK k W T) (posI LT LW LK k W T) (k + (k + k) + 1)) Pw *
        els.length <=
      ((LT + (LW + LK) + (k + (k + k))) * (1 + (k + (k + k) + 1) * (1 + (LT + (LW + LK)) * (d + 1))) + (LT + (LW + LK) + (k + (k + k)))) *
          (els.length ^ (LT + (LW + LK) + (k + (k + k))) * els.length ^ (LT + (LW + LK) + (k + (k + k)))) * els.length ^ (LT + (LW + LK)) +
        els.length ^ (LT + (LW + LK) + (k + (k + k))) * (els.length ^ (LT + (LW + LK) + (k + (k + k))) *
          ((famL K (LT + (LW + LK) + (k + (k + k))) (LT + (LW + LK)) (sgnI delta LT LW LK k W T) (posI LT LW LK k W T) (k + (k + k) + 1)).length *
            (ts.length * B))) * els.length
    \/
    ocnt K deq inv O ts els (LT + (LW + LK)) (1 + 1 * (1 + (LT + (LW + LK)) * (d + 1))) LU
        (famL K LU (LT + (LW + LK)) (usgn (fullU k W T ps)) (upos LT LW LK (fullU k W T ps)) 1) Pu * els.length <=
      (LU * (1 + 1 * (1 + (LT + (LW + LK)) * (d + 1))) + LU) * (els.length ^ LU * els.length ^ LU) * els.length ^ (LT + (LW + LK)) +
        els.length ^ LU * (els.length ^ LU *
          ((famL K LU (LT + (LW + LK)) (usgn (fullU k W T ps)) (upos LT LW LK (fullU k W T ps)) 1).length * (ts.length * B))) *
          els.length := by
  have g := tm_gap_no K hK h10 deq hdeq els hpw delta LT LW LK LU k W T d hT hW hk ps hLU hno P hP Pw Pb Pu
  cases g with
  | inl gb =>
    exact Or.inl (orc_one K hK h10 inv hinv deq hdeq els hc hpw d _ _ _ P hP O ts hdt hlt hts B hB _ (btCs_len K _) _
      (fun rs hr => Found.Pnp2255.bt_clQ K _ _ rs hr) Pb _ gb)
  | inr g2 =>
    cases g2 with
    | inl gw =>
      exact Or.inr (Or.inl (orc_one K hK h10 inv hinv deq hdeq els hc hpw d _ _ _ P hP O ts hdt hlt hts B hB _
        (allP_len K _ _ _ (allP_famL' K _ _ _ _ _)) _ (fun _ _ => rfl) Pw _ gw))
    | inr gu =>
      exact Or.inr (Or.inr (orc_one K hK h10 inv hinv deq hdeq els hc hpw d _ _ _ P hP O ts hdt hlt hts B hB _
        (allP_len K _ _ _ (allP_famL' K _ _ _ _ _)) _ (fun _ _ => rfl) Pu _ gu))

end Found.Pnp2256

#print axioms Found.Pnp2256.ocnt
#print axioms Found.Pnp2256.allP_len
#print axioms Found.Pnp2256.ar_fin
#print axioms Found.Pnp2256.orc_one
#print axioms Found.Pnp2256.orc_yes
#print axioms Found.Pnp2256.orc_no
