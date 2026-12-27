permit(principal, action, resource)
when { resource.tags.contains "public" };
