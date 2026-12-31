/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpImpulseThresholdRealTwoTapConvolution.CellBounds

/-!
# Integer coefficient tests for the twelve subintervals
-/

@[expose] public noncomputable section

namespace SharpImpulseThresholdRealTwoTapConvolution

open Filter MeasureTheory Polynomial Topology Finset

namespace Certificate

set_option maxHeartbeats 1500000 in
theorem cell_0 :
    (236569927 : ℝ) / 10 ^ 12 ≤
      ∫ v in (0 : ℝ) / 12..(1 : ℝ) / 12, 4 * v ^ 2 * smooth v := by
  have hp : 0 ≤ floorP (difference 1
      [306558645140, 24575180, 36861698, 24572013, 6139390, -3694, -1977, -526]) := by decide +kernel
  have h := cell_lower (by decide) (by decide) hp
  norm_num [cellIntegral, moment] at h ⊢
  exact le_trans (by norm_num) h

set_option maxHeartbeats 1500000 in
theorem cell_1 :
    (1659883176 : ℝ) / 10 ^ 12 ≤
      ∫ v in (1 : ℝ) / 12..(2 : ℝ) / 12, 4 * v ^ 2 * smooth v := by
  have hp : 0 ≤ floorP (difference 3
      [307049727164, 662392517, 330430389, 72834955, 5774094, -97509, -15783, -1323]) := by decide +kernel
  have h := cell_lower (by decide) (by decide) hp
  norm_num [cellIntegral, moment] at h ⊢
  exact le_trans (by norm_num) h

set_option maxHeartbeats 1500000 in
theorem cell_2 :
    (4560533359 : ℝ) / 10 ^ 12 ≤
      ∫ v in (2 : ℝ) / 12..(3 : ℝ) / 12, 4 * v ^ 2 * smooth v := by
  have hp : 0 ≤ floorP (difference 5
      [310366999490, 3031483668, 893550112, 111877389, 3498196, -386882, -29131, -11]) := by decide +kernel
  have h := cell_lower (by decide) (by decide) hp
  norm_num [cellIntegral, moment] at h ⊢
  exact le_trans (by norm_num) h

set_option maxHeartbeats 1500000 in
theorem cell_3 :
    (9199932933 : ℝ) / 10 ^ 12 ≤
      ∫ v in (3 : ℝ) / 12..(4 : ℝ) / 12, 4 * v ^ 2 * smooth v := by
  have hp : 0 ≤ floorP (difference 7
      [320940943974, 8023757707, 1611123962, 120058679, -1889699, -637344, -2689, 3675]) := by decide +kernel
  have h := cell_lower (by decide) (by decide) hp
  norm_num [cellIntegral, moment] at h ⊢
  exact le_trans (by norm_num) h

set_option maxHeartbeats 1500000 in
theorem cell_4 :
    (16297676062 : ℝ) / 10 ^ 12 ≤
      ∫ v in (4 : ℝ) / 12..(5 : ℝ) / 12, 4 * v ^ 2 * smooth v := by
  have hp : 0 ≤ floorP (difference 9
      [344343105653, 15798684814, 2237056212, 81162806, -7354088, -355536, 44183, 1607]) := by decide +kernel
  have h := cell_lower (by decide) (by decide) hp
  norm_num [cellIntegral, moment] at h ⊢
  exact le_trans (by norm_num) h

set_option maxHeartbeats 1500000 in
theorem cell_5 :
    (27229454223 : ℝ) / 10 ^ 12 ≤
      ∫ v in (5 : ℝ) / 12..(6 : ℝ) / 12, 4 * v ^ 2 * smooth v := by
  have hp : 0 ≤ floorP (difference 11
      [385411938458, 25466038966, 2530275329, 15527309, -8176994, 156652, 28737, -3046]) := by decide +kernel
  have h := cell_lower (by decide) (by decide) hp
  norm_num [cellIntegral, moment] at h ⊢
  exact le_trans (by norm_num) h

set_option maxHeartbeats 1500000 in
theorem cell_6 :
    (44008740976 : ℝ) / 10 ^ 12 ≤
      ∫ v in (6 : ℝ) / 12..(7 : ℝ) / 12, 4 * v ^ 2 * smooth v := by
  have hp : 0 ≤ floorP (difference 13
      [446464960191, 35528463893, 2444532253, -40762888, -5749126, 248848, -9868, -1814]) := by decide +kernel
  have h := cell_lower (by decide) (by decide) hp
  norm_num [cellIntegral, moment] at h ⊢
  exact le_trans (by norm_num) h

set_option maxHeartbeats 1500000 in
theorem cell_7 :
    (69055445508 : ℝ) / 10 ^ 12 ≤
      ∫ v in (7 : ℝ) / 12..(8 : ℝ) / 12, 4 * v ^ 2 * smooth v := by
  have hp : 0 ≤ floorP (difference 15
      [526889049064, 44650766743, 2078492090, -79183779, -4220174, 35233, -21483, -189]) := by decide +kernel
  have h := cell_lower (by decide) (by decide) hp
  norm_num [cellIntegral, moment] at h ⊢
  exact le_trans (by norm_num) h

set_option maxHeartbeats 1500000 in
theorem cell_8 :
    (104871942916 : ℝ) / 10 ^ 12 ≤
      ∫ v in (8 : ℝ) / 12..(9 : ℝ) / 12, 4 * v ^ 2 * smooth v := by
  have hp : 0 ≤ floorP (difference 17
      [623803288566, 51878103060, 1499657208, -115065151, -5204274, -238692, -25457, -680]) := by decide +kernel
  have h := cell_lower (by decide) (by decide) hp
  norm_num [cellIntegral, moment] at h ⊢
  exact le_trans (by norm_num) h

set_option maxHeartbeats 1500000 in
theorem cell_9 :
    (153636286727 : ℝ) / 10 ^ 12 ≤
      ∫ v in (9 : ℝ) / 12..(10 : ℝ) / 12, 4 * v ^ 2 * smooth v := by
  have hp : 0 ≤ floorP (difference 19
      [732544964682, 56305055913, 658560784, -170861504, -9422087, -652738, -50594, -3468]) := by decide +kernel
  have h := cell_lower (by decide) (by decide) hp
  norm_num [cellIntegral, moment] at h ⊢
  exact le_trans (by norm_num) h

set_option maxHeartbeats 1500000 in
theorem cell_10 :
    (216531840844 : ℝ) / 10 ^ 12 ≤
      ∫ v in (10 : ℝ) / 12..(11 : ℝ) / 12, 4 * v ^ 2 * smooth v := by
  have hp : 0 ≤ floorP (difference 21
      [846247050567, 56523712326, -659948998, -282979640, -20379344, -1747598, -161538, -15398]) := by decide +kernel
  have h := cell_lower (by decide) (by decide) hp
  norm_num [cellIntegral, moment] at h ⊢
  exact le_trans (by norm_num) h

set_option maxHeartbeats 1500000 in
theorem cell_11 :
    (292358842415 : ℝ) / 10 ^ 12 ≤
      ∫ v in (11 : ℝ) / 12..(12 : ℝ) / 12, 4 * v ^ 2 * smooth v := by
  have hp : 0 ≤ floorP (difference 23
      [953996257180, 49656957590, -3038610080, -553586685, -54174667, -6087579, -752159, -93495]) := by decide +kernel
  have h := cell_lower (by decide) (by decide) hp
  norm_num [cellIntegral, moment] at h ⊢
  exact le_trans (by norm_num) h

theorem smooth_integral_lower :
    0.9396471 < ∫ v in (0 : ℝ)..1, 4 * v ^ 2 * smooth v := by
  have hi (k : ℕ) (hk : k < 12) : IntervalIntegrable (fun v => 4 * v ^ 2 * smooth v)
      volume ((k : ℝ) / 12) (((k+1 : ℕ) : ℝ) / 12) := by
    have h : (k : ℝ) + 1 ≤ 12 := by exact_mod_cast hk
    apply ContinuousOn.intervalIntegrable
    have hc : ContinuousOn (fun v => 4 * v ^ 2 * smooth v) (Set.Icc 0 1) :=
      (continuousOn_const.mul (continuousOn_id.pow 2)).mul smooth_cont
    apply hc.mono
    rw [Set.uIcc_of_le (by push_cast; linarith)]
    exact Set.Icc_subset_Icc (by positivity) (by push_cast; linarith)
  have hs := intervalIntegral.sum_integral_adjacent_intervals
    (a := fun k : ℕ => (k : ℝ) / 12) hi
  norm_num [sum_range_succ] at hs
  have h := add_le_add cell_0 (
    add_le_add cell_1 (
    add_le_add cell_2 (
    add_le_add cell_3 (
    add_le_add cell_4 (
    add_le_add cell_5 (
    add_le_add cell_6 (
    add_le_add cell_7 (
    add_le_add cell_8 (
    add_le_add cell_9 (
    add_le_add cell_10 ( cell_11)))))))))))
  norm_num at h
  linarith only [hs, h]

end Certificate

end SharpImpulseThresholdRealTwoTapConvolution
