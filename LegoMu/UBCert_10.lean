module

public import LegoMu.UBCertFast

@[expose] public section

namespace LegoMu.UBCert

lemma gf_shard_10 : checkGFRangeFast 720 792 = true := by decide +kernel
lemma gp_shard_10 : checkGPRangeFast 680 748 = true := by decide +kernel

end LegoMu.UBCert
