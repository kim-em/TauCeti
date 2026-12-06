#!/bin/bash
# Poll a TauCeti PR via GraphQL and exit when its state, head, labels, checks, comments or review
# threads change. Usage: watch-pr.sh <number>. Backs off on API errors.
pr=$1
sig() {
  gh api graphql -f query="query{repository(owner:\"TauCetiProject\",name:\"TauCeti\"){pullRequest(number:$pr){state headRefOid labels(first:20){nodes{name}} comments(last:1){totalCount nodes{updatedAt}} reviewThreads(last:1){totalCount nodes{comments(last:1){totalCount nodes{updatedAt}}}} commits(last:1){nodes{commit{statusCheckRollup{state}}}}}}}" \
    --jq '.data.repository.pullRequest | [.state, .headRefOid, ([.labels.nodes[].name]|join(",")), (.comments.totalCount|tostring), (.comments.nodes[0].updatedAt // ""), (.reviewThreads.totalCount|tostring), (.reviewThreads.nodes[0].comments.totalCount // 0 | tostring), (.reviewThreads.nodes[0].comments.nodes[0].updatedAt // ""), (.commits.nodes[0].commit.statusCheckRollup.state // "")] | join("|")' 2>/dev/null
}
start=""; delay=60
while [ -z "$start" ]; do start=$(sig); [ -z "$start" ] && sleep 120; done
echo "start: $start"
while true; do
  sleep $delay
  now=$(sig)
  if [ -z "$now" ]; then delay=$(( delay < 600 ? delay * 2 : 600 )); continue; fi
  delay=60
  if [ "$now" != "$start" ]; then echo "before: $start"; echo "after:  $now"; exit 0; fi
done
