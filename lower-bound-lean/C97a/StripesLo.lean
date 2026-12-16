module

public import C97a.StripesLo0
public import C97a.StripesLo1
public import C97a.StripesLo2
public import C97a.StripesLo3
public import C97a.StripesLo4
public import C97a.StripesLo5
public import C97a.StripesLo6
public import C97a.StripesLo7
public import C97a.StripesLo8
public import C97a.StripesLo9
public import C97a.StripesLo10
public import C97a.StripesLo11
public import C97a.StripesLo12
public import C97a.StripesLo13
public import C97a.StripesLo14
public import C97a.StripesLo15
public import C97a.StripesLo16
public import C97a.StripesLo17
public import C97a.StripesLo18
public import C97a.StripesLo19
public import C97a.StripesLo20
public import C97a.StripesLo21
public import C97a.StripesLo22
public import C97a.StripesLo23
public import C97a.StripesLo24
public import C97a.StripesLo25
import C97a.SiMarchData2


@[expose] public section

open Real Finset

namespace ErdosC97a

def loMidsArr : Array (Array (Array Int)) := #[loMidsRow_0, loMidsRow_1, loMidsRow_2, loMidsRow_3, loMidsRow_4, loMidsRow_5, loMidsRow_6, loMidsRow_7, loMidsRow_8, loMidsRow_9, loMidsRow_10, loMidsRow_11, loMidsRow_12, loMidsRow_13, loMidsRow_14, loMidsRow_15, loMidsRow_16, loMidsRow_17, loMidsRow_18, loMidsRow_19, loMidsRow_20, loMidsRow_21, loMidsRow_22, loMidsRow_23, loMidsRow_24, loMidsRow_25, loMidsRow_26, loMidsRow_27, loMidsRow_28, loMidsRow_29, loMidsRow_30, loMidsRow_31]
def loRadsArr : Array (Array Int) := #[loRadsRow_0, loRadsRow_1, loRadsRow_2, loRadsRow_3, loRadsRow_4, loRadsRow_5, loRadsRow_6, loRadsRow_7, loRadsRow_8, loRadsRow_9, loRadsRow_10, loRadsRow_11, loRadsRow_12, loRadsRow_13, loRadsRow_14, loRadsRow_15, loRadsRow_16, loRadsRow_17, loRadsRow_18, loRadsRow_19, loRadsRow_20, loRadsRow_21, loRadsRow_22, loRadsRow_23, loRadsRow_24, loRadsRow_25, loRadsRow_26, loRadsRow_27, loRadsRow_28, loRadsRow_29, loRadsRow_30, loRadsRow_31]

private lemma loCheckAll (s n : ℕ) (hs : s < 32) (hn : n ≤ 20) :
    checkStripeFast S108 kap108LoArr e64_108 p2_4096_108 s n 0 10
      ((loMidsArr.getD s #[]).getD n #[]) ((loRadsArr.getD s #[]).getD n 0) = true := by
  match s with
  | 0 => rw [show loMidsArr.getD 0 #[] = loMidsRow_0 from rfl, show loRadsArr.getD 0 #[] = loRadsRow_0 from rfl]; exact loCheck_s_0 n hn
  | 1 => rw [show loMidsArr.getD 1 #[] = loMidsRow_1 from rfl, show loRadsArr.getD 1 #[] = loRadsRow_1 from rfl]; exact loCheck_s_1 n hn
  | 2 => rw [show loMidsArr.getD 2 #[] = loMidsRow_2 from rfl, show loRadsArr.getD 2 #[] = loRadsRow_2 from rfl]; exact loCheck_s_2 n hn
  | 3 => rw [show loMidsArr.getD 3 #[] = loMidsRow_3 from rfl, show loRadsArr.getD 3 #[] = loRadsRow_3 from rfl]; exact loCheck_s_3 n hn
  | 4 => rw [show loMidsArr.getD 4 #[] = loMidsRow_4 from rfl, show loRadsArr.getD 4 #[] = loRadsRow_4 from rfl]; exact loCheck_s_4 n hn
  | 5 => rw [show loMidsArr.getD 5 #[] = loMidsRow_5 from rfl, show loRadsArr.getD 5 #[] = loRadsRow_5 from rfl]; exact loCheck_s_5 n hn
  | 6 => rw [show loMidsArr.getD 6 #[] = loMidsRow_6 from rfl, show loRadsArr.getD 6 #[] = loRadsRow_6 from rfl]; exact loCheck_s_6 n hn
  | 7 => rw [show loMidsArr.getD 7 #[] = loMidsRow_7 from rfl, show loRadsArr.getD 7 #[] = loRadsRow_7 from rfl]; exact loCheck_s_7 n hn
  | 8 => rw [show loMidsArr.getD 8 #[] = loMidsRow_8 from rfl, show loRadsArr.getD 8 #[] = loRadsRow_8 from rfl]; exact loCheck_s_8 n hn
  | 9 => rw [show loMidsArr.getD 9 #[] = loMidsRow_9 from rfl, show loRadsArr.getD 9 #[] = loRadsRow_9 from rfl]; exact loCheck_s_9 n hn
  | 10 => rw [show loMidsArr.getD 10 #[] = loMidsRow_10 from rfl, show loRadsArr.getD 10 #[] = loRadsRow_10 from rfl]; exact loCheck_s_10 n hn
  | 11 => rw [show loMidsArr.getD 11 #[] = loMidsRow_11 from rfl, show loRadsArr.getD 11 #[] = loRadsRow_11 from rfl]; exact loCheck_s_11 n hn
  | 12 => rw [show loMidsArr.getD 12 #[] = loMidsRow_12 from rfl, show loRadsArr.getD 12 #[] = loRadsRow_12 from rfl]; exact loCheck_s_12 n hn
  | 13 => rw [show loMidsArr.getD 13 #[] = loMidsRow_13 from rfl, show loRadsArr.getD 13 #[] = loRadsRow_13 from rfl]; exact loCheck_s_13 n hn
  | 14 => rw [show loMidsArr.getD 14 #[] = loMidsRow_14 from rfl, show loRadsArr.getD 14 #[] = loRadsRow_14 from rfl]; exact loCheck_s_14 n hn
  | 15 => rw [show loMidsArr.getD 15 #[] = loMidsRow_15 from rfl, show loRadsArr.getD 15 #[] = loRadsRow_15 from rfl]; exact loCheck_s_15 n hn
  | 16 => rw [show loMidsArr.getD 16 #[] = loMidsRow_16 from rfl, show loRadsArr.getD 16 #[] = loRadsRow_16 from rfl]; exact loCheck_s_16 n hn
  | 17 => rw [show loMidsArr.getD 17 #[] = loMidsRow_17 from rfl, show loRadsArr.getD 17 #[] = loRadsRow_17 from rfl]; exact loCheck_s_17 n hn
  | 18 => rw [show loMidsArr.getD 18 #[] = loMidsRow_18 from rfl, show loRadsArr.getD 18 #[] = loRadsRow_18 from rfl]; exact loCheck_s_18 n hn
  | 19 => rw [show loMidsArr.getD 19 #[] = loMidsRow_19 from rfl, show loRadsArr.getD 19 #[] = loRadsRow_19 from rfl]; exact loCheck_s_19 n hn
  | 20 => rw [show loMidsArr.getD 20 #[] = loMidsRow_20 from rfl, show loRadsArr.getD 20 #[] = loRadsRow_20 from rfl]; exact loCheck_s_20 n hn
  | 21 => rw [show loMidsArr.getD 21 #[] = loMidsRow_21 from rfl, show loRadsArr.getD 21 #[] = loRadsRow_21 from rfl]; exact loCheck_s_21 n hn
  | 22 => rw [show loMidsArr.getD 22 #[] = loMidsRow_22 from rfl, show loRadsArr.getD 22 #[] = loRadsRow_22 from rfl]; exact loCheck_s_22 n hn
  | 23 => rw [show loMidsArr.getD 23 #[] = loMidsRow_23 from rfl, show loRadsArr.getD 23 #[] = loRadsRow_23 from rfl]; exact loCheck_s_23 n hn
  | 24 => rw [show loMidsArr.getD 24 #[] = loMidsRow_24 from rfl, show loRadsArr.getD 24 #[] = loRadsRow_24 from rfl]; exact loCheck_s_24 n hn
  | 25 => rw [show loMidsArr.getD 25 #[] = loMidsRow_25 from rfl, show loRadsArr.getD 25 #[] = loRadsRow_25 from rfl]; exact loCheck_s_25 n hn
  | 26 => rw [show loMidsArr.getD 26 #[] = loMidsRow_26 from rfl, show loRadsArr.getD 26 #[] = loRadsRow_26 from rfl]; exact loCheck_s_26 n hn
  | 27 => rw [show loMidsArr.getD 27 #[] = loMidsRow_27 from rfl, show loRadsArr.getD 27 #[] = loRadsRow_27 from rfl]; exact loCheck_s_27 n hn
  | 28 => rw [show loMidsArr.getD 28 #[] = loMidsRow_28 from rfl, show loRadsArr.getD 28 #[] = loRadsRow_28 from rfl]; exact loCheck_s_28 n hn
  | 29 => rw [show loMidsArr.getD 29 #[] = loMidsRow_29 from rfl, show loRadsArr.getD 29 #[] = loRadsRow_29 from rfl]; exact loCheck_s_29 n hn
  | 30 => rw [show loMidsArr.getD 30 #[] = loMidsRow_30 from rfl, show loRadsArr.getD 30 #[] = loRadsRow_30 from rfl]; exact loCheck_s_30 n hn
  | 31 => rw [show loMidsArr.getD 31 #[] = loMidsRow_31 from rfl, show loRadsArr.getD 31 #[] = loRadsRow_31 from rfl]; exact loCheck_s_31 n hn
  | s + 32 => omega

theorem loStripe_mem (s : ℕ) (hs : s < 32) (n : ℕ) (hn : n ≤ 20) (idx : ℕ) (hidx : idx < 10) :
    let M := 0 + idx
    let c_m : ℝ := ((2 * (32 * M + s) + 1 : ℕ) : ℝ) / 64
    let mid := ((loMidsArr.getD s #[]).getD n #[]).getD idx 0
    let rad := (loRadsArr.getD s #[]).getD n 0
    DIv.Mem S108
      (∑ k ∈ Finset.Icc 64 1536,
        gridKapReal k * ((k : ℝ) / 2048) ^ n *
          Real.cos (2 * Real.pi * c_m * ((k : ℝ) / 64) + (n : ℝ) * (Real.pi / 2)))
      ⟨mid - rad, mid + rad⟩ :=
  mem_of_checkStripeFast S108_pos kap108_mem e64_108_mem s n 0 10 (by omega)
    (p2_4096_108_mem s hs) (loCheckAll s n hs hn) idx hidx

end ErdosC97a
