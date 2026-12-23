module

public import LegoMu.UBCertFast

@[expose] public section

namespace LegoMu.UBCert

lemma gf_shard_15 : checkGFRangeFast 1080 1150 = true := by decide +kernel
lemma gp_shard_15 : checkGPRangeFast 1020 1078 = true := by decide +kernel

end LegoMu.UBCert
