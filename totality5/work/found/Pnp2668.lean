/-
  T330 piece 2668. found/Pnp2668 -- H67 path (i), piece K6d-13d: every small good circuit has a padded copy among
  the witness strings.
  A good circuit (C, o) of size at most s0 on n + 1 inputs is written as w = 1^o 0 ++ encG C ++ 0^p of length exactly
  L (Pnp2624 encoding, padded with false bits). Reading w as L gates (Pnp2665.toV) gives C followed by gates (0, 0)
  (gl_fs, Pnp2624.gl_enc), which is well formed (wfc_app, wfc_zg) of size L, so it lies in RW n L L; and the extra gates
  do not change wire o, so the copy has the same value on every input of length n + 1 (surr). The encoding length is
  at most (2 s0 + 1)(n + 1 + s0) (encG_le, enc_le). So hallE of Pnp2667.good_setE holds for R = RW n L L (hallE_W).
    * len_unC, ru_fs, gl_fs, len_zg, len_fs, wfc_zg, wfc_app, ble_t, wfcB_of, arith_enc, encG_le, enc_le, mem_of_cnt,
      mem_allBits, mem_map_of, surr, hallE_W.
  CIC dependence: none.
-/
import found.Pnp2667
namespace Found.Pnp2668
set_option autoImplicit false
open Found.Pnp8 (InL allBits)
open Found.Pnp23 (tr)
open Found.Pnp238 (readUn unC read_un)
open Found.Pnp679 (rdW)
open Found.Owf1 (count beqL)
open Found.Pnp2512 (NG runN WFC)
open Found.Pnp2600 (votes)
open Found.Pnp2603 (GoodR)
open Found.Pnp2607 (filt)
open Found.Pnp2623 (gl len_runN)
open Found.Pnp2624 (encG len_encG gl_enc runN_app runN_pre rdW_app)
open Found.Pnp2665 (toV wfcB goodB RW)
open Found.Owf140 (app_assoc')

theorem len_unC (i : Nat) : (unC i).length = i + 1 := by
  show (tr i ++ [false]).length = i + 1
  rw [Found.Pnp2621.len_app', Found.Owf147.tr_len]
  rfl

def fsL : Nat -> List Bool
  | 0 => []
  | p + 1 => false :: fsL p

theorem len_fs : forall p, (fsL p).length = p
  | 0 => rfl
  | p + 1 => congrArg (fun q => q + 1) (len_fs p)

theorem ru_fs : forall p, readUn (fsL p) = (0, fsL (Nat.pred p))
  | 0 => rfl
  | _ + 1 => rfl

def zg : Nat -> List NG
  | 0 => []
  | k + 1 => (0, 0) :: zg k

theorem len_zg : forall k, (zg k).length = k
  | 0 => rfl
  | k + 1 => congrArg (fun q => q + 1) (len_zg k)

theorem gl_fs : forall k p, gl k (fsL p) = zg k
  | 0, _ => rfl
  | k + 1, p => by
    show ((readUn (fsL p)).1, (readUn (readUn (fsL p)).2).1) :: gl k (readUn (readUn (fsL p)).2).2 = (0, 0) :: zg k
    rw [ru_fs p, ru_fs (Nat.pred p)]
    exact congrArg (List.cons (0, 0)) (gl_fs k _)

theorem wfc_zg (n : Nat) : forall k m, WFC (n + 1) m (zg k)
  | 0, _ => True.intro
  | k + 1, m =>
    ⟨⟨Nat.lt_of_lt_of_le (Nat.succ_pos n) (Nat.le_add_right _ _), Nat.lt_of_lt_of_le (Nat.succ_pos n) (Nat.le_add_right _ _)⟩,
      wfc_zg n k (m + 1)⟩

theorem wfc_app (n : Nat) : forall (C D : List NG) (m : Nat), WFC n m C -> WFC n (m + C.length) D -> WFC n m (C ++ D)
  | [], _, _, _, h => h
  | _ :: C, D, m, h, hD => ⟨h.1, wfc_app n C D (m + 1) h.2 (by rw [Nat.add_right_comm m 1 C.length]; exact hD)⟩

theorem ble_t {a b : Nat} (h : a ≤ b) : Nat.ble a b = true := Nat.ble_eq_true_of_le h

theorem wfcB_of (n : Nat) : forall (k : Nat) (C : List NG), WFC n k C -> wfcB n k C = true
  | _, [], _ => rfl
  | k, g :: C, h => by
    show (Nat.ble (g.1 + 1) (n + k) && Nat.ble (g.2 + 1) (n + k) && wfcB n (k + 1) C) = true
    rw [ble_t h.1.1, ble_t h.1.2, wfcB_of n (k + 1) C h.2]
    rfl

theorem arith_enc (a b e A c : Nat) (h1 : a ≤ A) (h2 : b ≤ A) (h3 : e ≤ 2 * c * (A + 1 + c)) :
    a + (b + e) ≤ 2 * (c + 1) * (A + (c + 1)) := by
  have eq : 2 * (c + 1) * (A + (c + 1)) = A + (A + 2 * c * (A + 1 + c)) + 2 * (c + 1) := by lib_nat
  rw [eq]
  exact Nat.le_trans (Nat.add_le_add h1 (Nat.add_le_add h2 h3)) (Nat.le_add_right _ _)

theorem encG_le (n : Nat) : forall (k : Nat) (C : List NG), WFC (n + 1) k C ->
    (encG C).length ≤ 2 * C.length * (n + 1 + k + C.length)
  | _, [], _ => Nat.zero_le _
  | k, g :: C, h => by
    show (unC g.1 ++ (unC g.2 ++ encG C)).length ≤ 2 * (C.length + 1) * (n + 1 + k + (C.length + 1))
    rw [Found.Pnp2621.len_app', Found.Pnp2621.len_app', len_unC, len_unC]
    exact arith_enc _ _ _ (n + 1 + k) C.length h.1.1 h.1.2 (encG_le n (k + 1) C h.2)

theorem enc_le (n s0 : Nat) (C : List NG) (o : Nat) (hw : WFC (n + 1) 0 C) (ho : o < n + 1 + C.length)
    (hs : C.length ≤ s0) : (unC o ++ encG C).length ≤ (2 * s0 + 1) * (n + 1 + s0) := by
  rw [Found.Pnp2621.len_app', len_unC]
  have e1 := encG_le n 0 C hw
  have eq : (2 * C.length + 1) * (n + 1 + C.length) = (n + 1 + C.length) + 2 * C.length * (n + 1 + 0 + C.length) := by lib_nat
  have step : o + 1 + (encG C).length ≤ (2 * C.length + 1) * (n + 1 + C.length) := by
    rw [eq]; exact Nat.add_le_add ho e1
  exact Nat.le_trans step (Nat.mul_le_mul (Nat.succ_le_succ (Nat.mul_le_mul_left 2 hs)) (Nat.add_le_add_left hs _))

theorem mem_of_cnt (p : List Bool -> Bool) : forall l : List (List Bool), 1 ≤ count p l ->
    Exists fun y => List.Mem y l /\ p y = true
  | [], h => absurd h (Nat.not_succ_le_zero 0)
  | a :: l, h => by
    cases hp : p a with
    | true => exact ⟨a, .head _, hp⟩
    | false =>
      have h' : 1 ≤ count p l + cond (p a) 1 0 := h
      rw [hp] at h'
      obtain ⟨y, hy, py⟩ := mem_of_cnt p l h'
      exact ⟨y, .tail _ hy, py⟩

theorem mem_allBits (L : Nat) (w : List Bool) (h : w.length = L) : List.Mem w (allBits L) := by
  have h1 := Found.Owf2.count_one L w h
  obtain ⟨y, hy, hb⟩ := mem_of_cnt _ _ (Nat.le_of_eq h1.symm)
  rw [<- Found.Pnp2656.beqL_eq y w hb]
  exact hy

theorem mem_map_of {A B : Type} (g : A -> B) (a : A) : forall l : List A, List.Mem a l -> List.Mem (g a) (l.map g)
  | _ :: _, .head _ => .head _
  | _ :: l, .tail _ h => .tail _ (mem_map_of g a l h)

/-- **A padded copy with the same value.** -/
theorem surr (n s0 L : Nat) (V : Prod (List NG) Nat) (hV : GoodR (n + 1) s0 V) (hL : (2 * s0 + 1) * (n + 1 + s0) ≤ L) :
    Exists fun V' => List.Mem V' (RW n L L) /\ forall y : List Bool, y.length = n + 1 -> votes y V' = votes y V := by
  obtain ⟨C, o⟩ := V
  obtain ⟨hw, ho, hs⟩ := hV
  have he : (unC o ++ encG C).length ≤ L := Nat.le_trans (enc_le n s0 C o hw ho hs) hL
  obtain ⟨p, hp⟩ := Found.Pnp765.le_ex _ _ he
  have hwl : (unC o ++ (encG C ++ fsL p)).length = L := by
    rw [<- app_assoc', Found.Pnp2621.len_app', len_fs, hp]
  have hCL : C.length ≤ L := by
    rw [hp]
    refine Nat.le_trans (len_encG C) (Nat.le_trans ?_ (Nat.le_add_right _ _))
    rw [Found.Pnp2621.len_app']
    exact Nat.le_add_left _ _
  obtain ⟨k, hk⟩ := Found.Pnp765.le_ex _ _ hCL
  have hT : toV L (unC o ++ (encG C ++ fsL p)) = (C ++ zg k, o) := by
    show (gl L (readUn (unC o ++ (encG C ++ fsL p))).2, (readUn (unC o ++ (encG C ++ fsL p))).1) = (C ++ zg k, o)
    rw [read_un, hk, gl_enc, gl_fs]
  have hlen : (C ++ zg k).length = L := by rw [Found.Pnp2621.len_app', len_zg, hk]
  have hgood : goodB n L (toV L (unC o ++ (encG C ++ fsL p))) = true := by
    rw [hT]
    show (wfcB (n + 1) 0 (C ++ zg k) && Nat.ble (o + 1) (n + 1 + (C ++ zg k).length) && Nat.ble (C ++ zg k).length L) = true
    have hw' : WFC (n + 1) 0 (C ++ zg k) := wfc_app (n + 1) C (zg k) 0 hw (wfc_zg n k _)
    have ho' : o + 1 ≤ n + 1 + (C ++ zg k).length := by
      rw [Found.Pnp2621.len_app']
      exact Nat.le_trans ho (Nat.add_le_add_left (Nat.le_add_right _ _) _)
    rw [wfcB_of (n + 1) 0 _ hw', ble_t ho', ble_t (Nat.le_of_eq hlen)]
    rfl
  refine ⟨(C ++ zg k, o), ?_, ?_⟩
  · rw [<- hT]
    exact mem_map_of (toV L) _ _ (Found.Pnp2662.mem_filt _ _ _ hgood (mem_allBits L _ hwl))
  · intro y hy
    show rdW (runN y (C ++ zg k)) o = rdW (runN y C) o
    rw [runN_app]
    obtain ⟨e, he'⟩ := runN_pre (zg k) (runN y C)
    rw [he', rdW_app _ _ _ (by rw [len_runN, hy]; exact ho)]

/-- **hallE for the witness-string list.** -/
theorem hallE_W (n s0 L : Nat) (hL : (2 * s0 + 1) * (n + 1 + s0) ≤ L) :
    forall V, GoodR (n + 1) s0 V -> Exists fun V' => List.Mem V' (RW n L L) /\
      forall y : List Bool, y.length = n + 1 -> votes y V' = votes y V :=
  fun V hV => surr n s0 L V hV hL

end Found.Pnp2668

#print axioms Found.Pnp2668.len_unC
#print axioms Found.Pnp2668.len_fs
#print axioms Found.Pnp2668.ru_fs
#print axioms Found.Pnp2668.len_zg
#print axioms Found.Pnp2668.gl_fs
#print axioms Found.Pnp2668.wfc_zg
#print axioms Found.Pnp2668.wfc_app
#print axioms Found.Pnp2668.ble_t
#print axioms Found.Pnp2668.wfcB_of
#print axioms Found.Pnp2668.arith_enc
#print axioms Found.Pnp2668.encG_le
#print axioms Found.Pnp2668.enc_le
#print axioms Found.Pnp2668.mem_of_cnt
#print axioms Found.Pnp2668.mem_allBits
#print axioms Found.Pnp2668.mem_map_of
#print axioms Found.Pnp2668.surr
#print axioms Found.Pnp2668.hallE_W
