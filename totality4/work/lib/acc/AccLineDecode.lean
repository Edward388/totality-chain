/-
  lib/acc/AccLineDecode.lean — T46 shared library, P vs NP cell 4 (A3-EW), PCP soundness algebra (P3 (B), the decoded
  function is a polynomial on every line): the choices τ = ((e, c), (h2, h1)) range over chL (|E|^2 |H|^2 of them).
  A choice is good at a when h1, h2 have length m, all node row tests of the shifted grid pass at parameter a + e, and
  the column vote at y = x + a h equals gdec y; then gdec y = p τ (a) with p τ the shifted row polynomial (col_decode,
  ev_shiftP). The bad choices at a number at most Bd = |ts| (|E| FT + |E| |H|^2) + Err (row_count, vote_count,
  dis_bound), so by line_glue one polynomial of degree ≤ D agrees with gdec on the whole line (line_dec) when
  Bd (K + 1) + |E| Bd < (K + 1) |chL| and 2K + D + 1 ≤ |E|.
    chL, allB, allB_mem, bool2, bool3, cnt_false, cnt_allB, beq_self, sumN_app, sumN_pairsL, cnt_nest, len_chL_mem, lenB, rowT, voteB, goodL, pL, eqF_eq, and_l, and_r,
    Bd, good_ok, bad_bound, line_dec
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccVoteCount

namespace LibAccLineDecode
open DetChain LibRing LibPoly LibKumTower LibAccMajVote LibAccLineFit LibAccMarkov LibAccAffBij LibAccSZMulti
open LibAccGridVote LibAccRowFail LibAccStrongMaj LibAccBilin LibAccShiftPoly LibAccRowCount LibAccVoteCount
open LibAccColDecode LibAccLineGlue LibAccRowCol LibAccCntPerm

section
variable {X Y : Type}

def allB (P : Y → Bool) : List Y → Bool
  | [] => true
  | t :: l => P t && allB P l

theorem allB_mem (P : Y → Bool) : ∀ l : List Y, allB P l = true → ∀ t, t ∈ l → P t = true
  | [], _, _, h => nomatch h
  | s :: l, h, t, ht => by
    have h' : (P s && allB P l) = true := h
    cases hs : P s with
    | false => rw [hs] at h'; exact nomatch h'
    | true =>
      rw [hs] at h'
      cases ht with
      | head => exact hs
      | tail _ h2 => exact allB_mem P l h' t h2

theorem bool2 (a b : Bool) : (!(a && b)) = (!a || !b) := by cases a <;> cases b <;> rfl

theorem bool3 (a b c : Bool) : (!(a && (b && c))) = (!a || (!b || !c)) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem cnt_false : ∀ T : List X, cntB (fun _ => false) T = 0
  | [] => rfl
  | _ :: T => (Nat.zero_add _).trans (cnt_false T)

theorem cnt_allB (T : List X) (P : X → Y → Bool) : ∀ l : List Y,
    cntB (fun τ => !(allB (P τ) l)) T ≤ sumN (fun t => cntB (fun τ => !(P τ t)) T) l
  | [] => by
    show cntB (fun _ => false) T ≤ 0
    exact Nat.le_of_eq (cnt_false T)
  | t :: l => by
    refine Nat.le_trans (cnt_mono _ (fun τ => !(P τ t) || !(allB (P τ) l))
      (fun τ h => by
        have h' : (!(P τ t && allB (P τ) l)) = true := h
        rw [bool2] at h'; exact h') T) ?_
    exact Nat.le_trans (cnt_or _ _ T) (Nat.add_le_add_left (cnt_allB T P l) _)

theorem beq_self : ∀ n : Nat, Nat.beq n n = true
  | 0 => rfl
  | n + 1 => beq_self n

theorem sumN_app (f : X → Nat) : ∀ l1 l2 : List X, sumN f (l1 ++ l2) = sumN f l1 + sumN f l2
  | [], l2 => (Nat.zero_add _).symm
  | x :: l1, l2 => by
    show f x + sumN f (l1 ++ l2) = (f x + sumN f l1) + sumN f l2
    rw [sumN_app f l1 l2, Nat.add_assoc]

theorem sumN_pairsL (f : X × Y → Nat) (ys : List Y) : ∀ xs : List X,
    sumN f (pairsL ys xs) = sumN (fun x => sumN (fun y => f (x, y)) ys) xs
  | [] => rfl
  | x :: xs => by
    show sumN f (ys.map (fun y => (x, y)) ++ pairsL ys xs) = _ + _
    rw [sumN_app, ← sumN_map f (fun y => (x, y)) ys, sumN_pairsL f ys xs]

end

variable {R : Type} (F : FFData R)

/-- The grid choices ((e, c), (h2, h1)). -/
def chL (m : Nat) : List ((R × R) × (List R × List R)) :=
  pairsL (pairsL (polysL F.els m) (polysL F.els m)) (pairsL F.els F.els)

theorem cnt_nest (m : Nat) (c : (R × R) × (List R × List R) → Bool) :
    cntB c (chL F m) = sumN (fun e => sumN (fun c' => sumN (fun h2 => cntB (fun h1 => c ((e, c'), (h2, h1)))
      (polysL F.els m)) (polysL F.els m)) F.els) F.els := by
  unfold chL
  rw [cnt_pairs, sumN_pairsL]
  exact sumN_congr' _ _ (fun e => sumN_congr' _ _ (fun c' => cnt_pairs _ _ _) F.els) F.els

theorem len_chL_mem (m : Nat) (τ : (R × R) × (List R × List R)) (h : τ ∈ chL F m) :
    τ.2.2.length = m ∧ τ.2.1.length = m := by
  have h2 := mem_pairs_snd _ _ τ h
  exact ⟨len_polysL_mem F.els m _ (mem_pairs_snd _ _ τ.2 h2), len_polysL_mem F.els m _ (mem_pairsL_fst _ τ.2 _ h2)⟩

def lenB (m : Nat) (τ : (R × R) × (List R × List R)) : Bool := Nat.beq τ.2.2.length m && Nat.beq τ.2.1.length m

def rowT (ts : List R) (f : List R → R) (x h : List R) (a : R) (τ : (R × R) × (List R × List R)) (tj : R) : Bool :=
  testOK F ts f (aff F (aff F x (F.K.neg τ.1.1) h) (sub F.K tj τ.1.2) τ.2.2) (aff F h (sub F.K tj τ.1.2) τ.2.1) (F.K.add a τ.1.1)

def voteB (ts : List R) (f : List R → R) (m : Nat) (y : List R) (a : R) (τ : (R × R) × (List R × List R)) : Bool :=
  eqF F (gdec F ts f m y) (vote F ts f y (aff F τ.2.2 (F.K.add a τ.1.1) τ.2.1) τ.1.2)

/-- The good choices at parameter a on the line (x, h). -/
def goodL (ts : List R) (f : List R → R) (m : Nat) (x h : List R) (τ : (R × R) × (List R × List R)) (a : R) : Bool :=
  lenB m τ && (allB (rowT F ts f x h a τ) ts && voteB F ts f m (aff F x a h) a τ)

/-- The polynomial attached to a choice. -/
def pL (ts : List R) (f : List R → R) (x h : List R) (τ : (R × R) × (List R × List R)) : List R :=
  shiftP F.K τ.1.1 (rowP F ts (rowL F ts f (aff F x (F.K.neg τ.1.1) h) h τ.2.2 τ.2.1 τ.1.2) τ.1.2)

theorem eqF_eq (u v : R) (h : eqF F u v = true) : u = v := by
  unfold eqF at h
  cases hd : F.dec u v with
  | isTrue e => exact e
  | isFalse _ => rw [hd] at h; exact nomatch h

theorem and_l {a b : Bool} (h : (a && b) = true) : a = true := by
  cases a with
  | true => rfl
  | false => exact nomatch h

theorem and_r {a b : Bool} (h : (a && b) = true) : b = true := by
  cases a with
  | true => exact h
  | false => exact nomatch h

theorem good_ok (D : Nat) (ts : List R) (hd : Dist ts) (hn : ts.length = D + 1) (f : List R → R) (m : Nat)
    (x h : List R) (hx : x.length = m) (hh : h.length = m) (τ : (R × R) × (List R × List R)) (a : R)
    (hg : goodL F ts f m x h τ a = true) :
    gdec F ts f m (aff F x a h) = ev F.K (pL F ts f x h τ) a := by
  have hl := and_l hg
  have hr := and_r hg
  have l1 : τ.2.2.length = m := Nat.eq_of_beq_eq_true (and_l hl)
  have l2 : τ.2.1.length = m := Nat.eq_of_beq_eq_true (and_r hl)
  have hrows := allB_mem _ ts (and_l hr)
  have hv := eqF_eq F _ _ (and_r hr)
  have hxh : x.length = h.length := hx.trans hh.symm
  have ey : aff F (aff F x (F.K.neg τ.1.1) h) (F.K.add a τ.1.1) h = aff F x a h := by
    rw [aff_aff F _ _ x h hxh]
    exact aff_eqc F x h _ _ (by lib_ring)
  have lx : (aff F x (F.K.neg τ.1.1) h).length = h.length := len_aff F _ _ h
  have cd := col_decode F D ts hd hn f (gdec F ts f m) (aff F x (F.K.neg τ.1.1) h) h τ.2.2 τ.2.1 lx
    (lx.trans (hh.trans l1.symm)) (lx.trans (hh.trans l2.symm)) τ.1.2 (F.K.add a τ.1.1) hrows
    (by rw [ey]; exact hv)
  rw [ey] at cd
  rw [cd]
  unfold pL
  rw [ev_shiftP]

/-- The bound on bad choices at one parameter. -/
def Bd (ts : List R) (f : List R → R) (m : Nat) : Nat :=
  ts.length * (F.els.length * sumN (fun s => FAt F ts f m s) F.els +
      F.els.length * ((polysL F.els m).length * (polysL F.els m).length)) +
    ts.length * (2 * (F.els.length * sumN (fun p : List R × R => failB F ts f m p.1 p.2) (pairsL F.els (polysL F.els m)) +
      (pairsL F.els (polysL F.els m)).length * (polysL F.els m).length))

theorem bad_bound (ts : List R) (f : List R → R) (m : Nat) (x h : List R) (hh : h.length = m) (a : R) :
    cntB (fun τ => !(goodL F ts f m x h τ a)) (chL F m) ≤ Bd F ts f m := by
  let T := chL F m
  let y := aff F x a h
  have hy : y.length = m := (len_aff F x a h).trans hh
  have s1 := cnt_mono (fun τ => !(goodL F ts f m x h τ a))
    (fun τ => !(lenB m τ) || (!(allB (rowT F ts f x h a τ) ts) || !(voteB F ts f m y a τ)))
    (fun τ hb => by
      have hb' : (!(lenB m τ && (allB (rowT F ts f x h a τ) ts && voteB F ts f m y a τ))) = true := hb
      rw [bool3] at hb'; exact hb') T
  have s2 := cnt_or (fun τ => !(lenB m τ)) (fun τ => !(allB (rowT F ts f x h a τ) ts) || !(voteB F ts f m y a τ)) T
  have s3 := cnt_or (fun τ => !(allB (rowT F ts f x h a τ) ts)) (fun τ => !(voteB F ts f m y a τ)) T
  have z0 : cntB (fun τ => !(lenB m τ)) T = 0 := by
    rw [cntB_congr_mem _ (fun _ => false) T (fun τ hτ => by
      have q := len_chL_mem F m τ hτ
      show (!(Nat.beq τ.2.2.length m && Nat.beq τ.2.1.length m)) = false
      rw [q.1, q.2, beq_self]; rfl)]
    exact cnt_false T
  have rows : cntB (fun τ => !(allB (rowT F ts f x h a τ) ts)) T ≤
      ts.length * (F.els.length * sumN (fun s => FAt F ts f m s) F.els +
        F.els.length * ((polysL F.els m).length * (polysL F.els m).length)) := by
    refine Nat.le_trans (cnt_allB T (fun τ tj => rowT F ts f x h a τ tj) ts) ?_
    refine sum_bound _ _ ts (fun tj _ => ?_)
    rw [cnt_nest]
    exact row_count F ts f m x h a tj
  have votes : cntB (fun τ => !(voteB F ts f m y a τ)) T ≤
      ts.length * (2 * (F.els.length * sumN (fun p : List R × R => failB F ts f m p.1 p.2) (pairsL F.els (polysL F.els m)) +
        (pairsL F.els (polysL F.els m)).length * (polysL F.els m).length)) := by
    rw [cnt_nest]
    refine Nat.le_trans (Nat.le_of_eq (vote_count F ts f m y a)) (Nat.le_trans (Nat.le_of_eq ?_) (dis_bound F ts f m y hy))
    rw [len_pairsL]
    generalize cntB (fun b => !(eqF F (gdec F ts f m y) (vote F ts f y b.1 b.2))) (pairsL F.els (polysL F.els m)) = k
    generalize F.els.length = E
    generalize (polysL F.els m).length = H
    lib_nat
  unfold Bd
  refine Nat.le_trans s1 (Nat.le_trans s2 ?_)
  rw [z0, Nat.zero_add]
  exact Nat.le_trans s3 (Nat.add_le_add rows votes)

/-- **The decoded function is a polynomial of degree ≤ D on every line.** -/
theorem line_dec (D K : Nat) (ts : List R) (hd : Dist ts) (hn : ts.length = D + 1) (f : List R → R) (m : Nat)
    (x h : List R) (hx : x.length = m) (hh : h.length = m)
    (hT : Bd F ts f m * (K + 1) + F.els.length * Bd F ts f m < (K + 1) * (chL F m).length)
    (hAK : 2 * K + (D + 1) ≤ F.els.length) :
    ∃ p : List R, p.length ≤ D + 1 ∧ ∀ a, a ∈ F.els → gdec F ts f m (aff F x a h) = ev F.K p a := by
  match line_glue F D K (Bd F ts f m) (chL F m) F.els F.dist (fun a => gdec F ts f m (aff F x a h)) (pL F ts f x h)
      (fun τ => Nat.le_trans (len_shiftP F.K _ _) (len_rowP F D ts _ (fun _ => len_LP F D ts hn f _ _) _))
      (fun τ a => goodL F ts f m x h τ a) (fun τ a hg => good_ok F D ts hd hn f m x h hx hh τ a hg)
      (fun a _ => bad_bound F ts f m x h hh a) hT hAK with
  | ⟨τ0, _, hτ⟩ => exact ⟨pL F ts f x h τ0, Nat.le_trans (len_shiftP F.K _ _) (len_rowP F D ts _ (fun _ => len_LP F D ts hn f _ _) _), hτ⟩

end LibAccLineDecode

#print axioms LibAccLineDecode.allB_mem
#print axioms LibAccLineDecode.bool2
#print axioms LibAccLineDecode.bool3
#print axioms LibAccLineDecode.cnt_false
#print axioms LibAccLineDecode.cnt_allB
#print axioms LibAccLineDecode.beq_self
#print axioms LibAccLineDecode.sumN_app
#print axioms LibAccLineDecode.sumN_pairsL
#print axioms LibAccLineDecode.cnt_nest
#print axioms LibAccLineDecode.len_chL_mem
#print axioms LibAccLineDecode.eqF_eq
#print axioms LibAccLineDecode.and_l
#print axioms LibAccLineDecode.and_r
#print axioms LibAccLineDecode.good_ok
#print axioms LibAccLineDecode.bad_bound
#print axioms LibAccLineDecode.line_dec
